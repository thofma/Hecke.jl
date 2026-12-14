struct AssociativeAlgebraOrderLegacyMap{D <: AssociativeAlgebraOrder,
                                       C <: Union{Hecke.AlgAssAbsOrd,
                                                  Hecke.AlgAssRelOrd}} <:
       Hecke.Map{D, C, Hecke.HeckeMap, AssociativeAlgebraOrderLegacyMap}
  domain::D
  codomain::C
end

Hecke.domain(f::AssociativeAlgebraOrderLegacyMap) = f.domain
Hecke.codomain(f::AssociativeAlgebraOrderLegacyMap) = f.codomain

@doc raw"""
    to_old_world(O::AssociativeAlgebraOrder)

Return a cached map from `O` to a legacy order in the same ambient algebra.
The codomain is an `AlgAssAbsOrd` for PID coefficients and an `AlgAssRelOrd`
for number-field order coefficients. Other Dedekind domains are unsupported
by this bridge.

The map and its preimage convert order elements through the shared ambient
algebra. They also convert algebra lattices to legacy ideals and back,
including fractional and smaller-rank lattices. Images retain declared
sidedness. Preimages use positive sidedness flags relative to the codomain;
without these, they return coefficient lattices. Use
`preimage(f, J; side = :left)`, `:right`, or `:twosided` to check and restore
an action explicitly, or `side = :scalar` to forget it. Preimages of ideals
are lattices, including when the input ideal is integral.

Defining matrices and coefficient ideals are copied across the bridge.
Repeated calls preserve both map and codomain identity.
Conversion preserves the coefficient and rank restrictions of individual
legacy algorithms.
"""
function to_old_world(O::AssociativeAlgebraOrder)
  return get_attribute!(O, :to_old_world) do
    A, R = algebra(O), base_ring(O)
    OO = if _ring_type(R) === _PID
      Hecke.order(A, R, basis_matrix(O); cached = false)
    else
      @req R isa Hecke.NumFieldOrder && base_ring(A) isa Hecke.NumField "No legacy order representation for this coefficient ring"
      B = basis_pmatrix(O)
      if iszero(dim(A))
        # The legacy full-rank pseudo-HNF requires a nonempty matrix.
        Hecke.order_type(A)(A, B)
      else
        Hecke.order(A, B)
      end
    end
    set_attribute!(OO, :associative_algebra_order, O)
    AssociativeAlgebraOrderLegacyMap(O, OO)
  end
end

@doc raw"""
    AssociativeAlgebraOrder(O::AlgAssAbsOrd)

Convert a legacy absolute order to the common order representation. Cache the
conversion on `O` so that repeated conversions preserve parent identity, and
retain `O` as the codomain of `to_old_world` on the result.
"""
function AssociativeAlgebraOrder(O::Hecke.AlgAssAbsOrd)
  return get_attribute!(O, :associative_algebra_order) do
    N = AssociativeAlgebraOrder(lattice(algebra(O), base_ring(O),
                                       basis_matrix(O)); check = false)
    set_attribute!(N, :to_old_world, AssociativeAlgebraOrderLegacyMap(N, O))
    N
  end::AssociativeAlgebraOrder{base_ring_type(typeof(O)),
                               _ring_type(base_ring_type(typeof(O))),
                               algebra_type(typeof(O))}
end

function image(f::AssociativeAlgebraOrderLegacyMap,
               x::AssociativeAlgebraOrderElem)
  @req parent(x) === Hecke.domain(f) "The element has a different order"
  return Hecke.codomain(f)(elem_in_algebra(x; copy = false))
end

function preimage(f::AssociativeAlgebraOrderLegacyMap,
                  x::Union{Hecke.AlgAssAbsOrdElem, Hecke.AlgAssRelOrdElem})
  @req parent(x) === Hecke.codomain(f) "The element has a different order"
  return Hecke.domain(f)(elem_in_algebra(x))
end

function image(f::AssociativeAlgebraOrderLegacyMap,
               I::AssociativeAlgebraLattice)
  O, OO = Hecke.domain(f), Hecke.codomain(f)
  A, R = algebra(O), base_ring(O)
  @req ambient_space(I) === A "The lattice has a different ambient algebra"
  @req coefficient_ring(I) === R "The coefficient rings do not agree"
  @req base_ring(I) === O || base_ring(I) === R "The lattice has a different acting order"
  side = base_ring(I) === O ? I.side : :nothing
  B = OO isa Hecke.AlgAssRelOrd ? basis_pmatrix(I) : basis_matrix(I)
  in_hnf = iszero(dim(A))
  if OO isa Hecke.AlgAssRelOrd
    # Legacy relative ideals retain dim(A) rows, including zero rows at the
    # top. The constructor normalizes arbitrary supplied pseudo-bases.
    n = dim(A) - Hecke.nrows(B)
    if n > 0
      Z = zero_matrix(base_ring(A), n, dim(A))
      C = [Hecke.fractional_ideal(R, one(R)) for _ in 1:n]
      B = vcat(Hecke.pseudo_matrix(R, Z, C), B)
      B = Hecke.pseudo_hnf_kb(B, :lowerleft)
      in_hnf = true
    end
  end
  J = Hecke.ideal(A, OO, B; side, M_in_hnf = in_hnf)
  if iszero(I) && J isa Hecke.AlgAssRelOrdIdl
    # Also makes the empty, zero-dimensional relative ideal usable.
    J.iszero = 1
  end
  return J
end

function image(f::AssociativeAlgebraOrderLegacyMap,
               I::AssociativeAlgebraOrderIdeal)
  @req base_ring(I) === Hecke.domain(f) "The ideal has a different order"
  return image(f, underlying_lattice(I))
end

@doc raw"""
    preimage(f::AssociativeAlgebraOrderLegacyMap, J; side = nothing)

Return the lattice represented by the legacy ideal `J`, using the original
algebra and coefficient ring of `domain(f)`. A recorded order must be exactly
`codomain(f)`. Without a recorded order, sidedness flags are ignored.

By default retain certified left, right, or two-sided action, and otherwise
return a coefficient lattice. Set `side` to `:left`, `:right`, or `:twosided`
to verify that action, or to `:scalar` to return a coefficient lattice.
"""
function preimage(f::AssociativeAlgebraOrderLegacyMap,
                  J::Union{Hecke.AlgAssAbsOrdIdl, Hecke.AlgAssRelOrdIdl};
                  side::Union{Nothing, Symbol} = nothing)
  O, OO = Hecke.domain(f), Hecke.codomain(f)
  A, R = algebra(O), base_ring(O)
  @req (OO isa Hecke.AlgAssAbsOrd) == (J isa Hecke.AlgAssAbsOrdIdl) "The legacy ideal has a different coefficient representation"
  @req algebra(J) === A "The ideal has a different ambient algebra"
  B = J isa Hecke.AlgAssAbsOrdIdl ? basis_matrix(J) :
                                  Hecke.basis_pmatrix(J)
  S = J isa Hecke.AlgAssAbsOrdIdl ? base_ring(J) : base_ring(B)
  @req S === R "The coefficient rings do not agree"
  has_order = isdefined(J, :order)
  @req !has_order || Hecke.order(J) === OO "The ideal has a different order"
  @req side === nothing || side in (:scalar, :left, :right, :twosided) "Invalid lattice action"
  action = if side !== nothing
    side
  elseif has_order && J.isleft == 1 && J.isright == 1
    :twosided
  elseif has_order && J.isleft == 1
    :left
  elseif has_order && J.isright == 1
    :right
  else
    :scalar
  end
  L = if J isa Hecke.AlgAssRelOrdIdl
    # Legacy pseudo-bases are in lower-left HNF. Drop their zero rows and
    # reuse that normal form, including for singular and empty ideals.
    m = Hecke.nrows(B)
    k = something(findfirst(i -> !Hecke.is_zero_row(matrix(B), i), 1:m),
                  m + 1)
    B = Hecke.sub(B, k:m, 1:Hecke.ncols(B))
    lattice(A, R, B; is_basis_matrix = true)
  else
    lattice(A, R, B)
  end
  if action === :scalar
    return L
  end
  return lattice(A, O, L; side = action, check = side !== nothing)
end
