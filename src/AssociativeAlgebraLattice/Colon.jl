################################################################################
#
#  Colons
#
################################################################################

function _colon_module(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice;
                       side::Symbol = :left)
  _check_compatible(coefficient_lattice(L), coefficient_lattice(M))
  @req ambient_space(L) isa AbstractAssociativeAlgebra "Colons require an algebra ambient"
  @req is_full_lattice(L) && is_full_lattice(M) "The lattices must have full rank"
  @req side in (:left, :right) "The side must be :left or :right"
  A = algebra(L)
  @req has_one(A) "The ambient algebra must have an identity"
  product = side === :left ?
    ((x, m) -> coefficients(A(x)*A(m); copy = false)) :
    ((x, m) -> coefficients(A(m)*A(x); copy = false))
  # Since M spans the unital algebra, these constraints have a full dual
  # span. The module preimage therefore is a full lattice, including in rank 0.
  return EmbeddedModules.bilinear_preimage(underlying_module(L),
            underlying_module(M), product, dim(A); overstructure = A)
end

@doc raw"""
    colon(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice; side = :left)

For compatible full lattices in a unital algebra `A`, return the lattice
`{x in A | x*M is contained in L}` if `side` is `:left`, or
`{x in A | M*x is contained in L}` if `side` is `:right`. Support PID and
Dedekind coefficients through embedded-module duality and bilinear preimages.
"""
function colon(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice;
               side::Symbol = :left)
  N = _colon_module(L, M; side)
  return lattice(algebra(L), coefficient_ring(L), N)
end

@doc raw"""
    divexact_left(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice;
                  check = true)

Return the largest coefficient lattice `Q` with `M*Q` contained in `L`.
Require compatible full lattices in a unital algebra. With `check = true`,
require `M*Q == L` as coefficient lattices.
"""
function divexact_left(L::AssociativeAlgebraLattice,
                       M::AssociativeAlgebraLattice; check::Bool = true)
  Q = colon(L, M; side = :right)
  @req !check || coefficient_lattice(M)*Q == coefficient_lattice(L) "Division is not exact"
  return Q
end

@doc raw"""
    divexact_right(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice;
                   check = true)

Return the largest coefficient lattice `Q` with `Q*M` contained in `L`.
Require compatible full lattices in a unital algebra. With `check = true`,
require `Q*M == L` as coefficient lattices.
"""
function divexact_right(L::AssociativeAlgebraLattice,
                        M::AssociativeAlgebraLattice; check::Bool = true)
  Q = colon(L, M; side = :left)
  @req !check || Q*coefficient_lattice(M) == coefficient_lattice(L) "Division is not exact"
  return Q
end

@doc raw"""
    is_invertible(L::AssociativeAlgebraLattice)

Return `(flag, J)`, testing invertibility of a full lattice in a unital
algebra. For a coefficient lattice, the defining identities are
`L*J = left_order(L)` and `J*L = right_order(L)`, as coefficient modules.
For an order lattice, additionally require its acting order to equal the
multiplier order on each declared side. Thus a right ideal may have a
different left order, whereas a two-sided ideal must have both multiplier
orders equal to its acting order.

The candidate is the left colon of the right multiplier order by `L`,
following the colon characterization used by the legacy ideal inverses.
Verify both product identities; full rank alone does not imply invertibility.
The candidate has the opposite declared action and may be fractional.
On failure, the second return value is not guaranteed to be an inverse.
"""
@attr Tuple{Bool, T} function is_invertible(L::T) where
                            {T <: AssociativeAlgebraLattice}
  @req ambient_space(L) isa AbstractAssociativeAlgebra "Ideal inversion requires an algebra ambient"
  @req has_one(algebra(L)) "The ambient algebra must have an identity"
  side = L.side === :left ? :right : L.side === :right ? :left : L.side
  if !is_full_lattice(L)
    Z = EmbeddedModules._zero_module_like(underlying_module(L))
    return false, _lattice_like(L, Z; side)
  end

  C = coefficient_lattice(L)
  Ml, Mr = _left_order_module(C), _right_order_module(C)
  Or = lattice(algebra(L), coefficient_ring(L), Mr)
  J = colon(Or, C; side = :left)
  flag = underlying_module(C*J) == Ml && underlying_module(J*C) == Mr
  if base_ring(L) !== coefficient_ring(L)
    M = underlying_module(base_ring(L))
    flag = flag && (!(L.side in (:left, :twosided)) || Ml == M) &&
                   (!(L.side in (:right, :twosided)) || Mr == M)
  end
  N = _lattice_like(L, underlying_module(J); side)
  if flag
    # The verified identities also identify the inverse's multiplier modules.
    set_attribute!(N, :left_order_module, Mr)
    set_attribute!(N, :right_order_module, Ml)
  end
  return flag, N
end

@doc raw"""
    inv(L::AssociativeAlgebraLattice)

Return the inverse lattice with the opposite declared action. The lattice
must be invertible in the sense of `is_invertible`; otherwise throw an error.
The result may be fractional, even if `L` is integral.
"""
function inv(L::AssociativeAlgebraLattice)
  flag, J = is_invertible(L)
  @req flag "The lattice is not an invertible ideal for its declared action"
  return J
end
