function _check_quotient_ideal(O::AssociativeAlgebraOrder,
                               I::AssociativeAlgebraOrderIdeal)
  @req base_ring(I) === O "The ideal belongs to a different order"
  @req is_left_ideal(I) && is_right_ideal(I) "The ideal must be two-sided"
end

@doc raw"""
    quo(O::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal)

Return the quotient ring `O/I` and its projection from `O`. Require a
two-sided ideal of exactly `O`. The additive quotient can have torsion
and supports PID and maximal Dedekind coefficient rings. Use
`preimage(f, x)` for a representative in `O`.
"""
function quo(O::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal)
  _check_quotient_ideal(O, I)
  _, q = quo(underlying_module(O), underlying_module(I))
  Q = AssociativeAlgebraOrderQuotient(I, q)
  return Q, _hom(O, _OrderQuotientMapData(Q); check = false)
end

ideal(Q::AssociativeAlgebraOrderQuotient) = Q.ideal
base_ring(Q::AssociativeAlgebraOrderQuotient) = base_ring(base_ring(ideal(Q)))
parent(x::AssociativeAlgebraOrderQuotientElem) = x.parent

elem_type(::Type{Q}) where {I, M, V,
    Q <: AssociativeAlgebraOrderQuotient{I, M, V}} =
  AssociativeAlgebraOrderQuotientElem{Q, elem_type(V)}

parent_type(::Type{AssociativeAlgebraOrderQuotientElem{Q, E}}) where {Q, E} = Q
is_exact_type(::Type{<:AssociativeAlgebraOrderQuotientElem}) = true
is_domain_type(::Type{<:AssociativeAlgebraOrderQuotientElem}) = false

promote_rule(::Type{E}, ::Type{S}) where
  {E <: AssociativeAlgebraOrderQuotientElem, S <: RingElem} = E

function (Q::AssociativeAlgebraOrderQuotient)(x::AssociativeAlgebraOrderElem)
  @req parent(x) === base_ring(ideal(Q)) "The element has a different order"
  return AssociativeAlgebraOrderQuotientElem(Q, Q.projection(elem_in_module(x)))
end

function (Q::AssociativeAlgebraOrderQuotient)(x::AssociativeAlgebraOrderQuotientElem)
  @req parent(x) === Q "The element has a different quotient ring"
  return x
end

(Q::AssociativeAlgebraOrderQuotient)(a::Union{IntegerUnion, RingElem}) =
  Q(base_ring(ideal(Q))(a))
(Q::AssociativeAlgebraOrderQuotient)() = zero(Q)

zero(Q::AssociativeAlgebraOrderQuotient) =
  AssociativeAlgebraOrderQuotientElem(Q, zero(codomain(Q.projection)))
one(Q::AssociativeAlgebraOrderQuotient) = Q(one(base_ring(ideal(Q))))
iszero(x::AssociativeAlgebraOrderQuotientElem) = iszero(x.elem)
isone(x::AssociativeAlgebraOrderQuotientElem) = x == one(parent(x))

function +(x::AssociativeAlgebraOrderQuotientElem,
           y::AssociativeAlgebraOrderQuotientElem)
  @req parent(x) === parent(y) "The elements have different quotient rings"
  return AssociativeAlgebraOrderQuotientElem(parent(x), x.elem + y.elem)
end

-(x::AssociativeAlgebraOrderQuotientElem) =
  AssociativeAlgebraOrderQuotientElem(parent(x), -x.elem)
-(x::AssociativeAlgebraOrderQuotientElem, y::AssociativeAlgebraOrderQuotientElem) =
  x + (-y)

function _quotient_lift(x::AssociativeAlgebraOrderQuotientElem)
  Q = parent(x)
  return base_ring(ideal(Q))(preimage(Q.projection, x.elem); check = false)
end

function *(x::AssociativeAlgebraOrderQuotientElem,
           y::AssociativeAlgebraOrderQuotientElem)
  @req parent(x) === parent(y) "The elements have different quotient rings"
  return parent(x)(_quotient_lift(x)*_quotient_lift(y))
end

inv(x::AssociativeAlgebraOrderQuotientElem) =
  parent(x)(invmod(_quotient_lift(x), ideal(parent(x))))

function is_invertible(x::AssociativeAlgebraOrderQuotientElem)
  Q = parent(x)
  flag, y = _inverse_mod(_quotient_lift(x), ideal(Q); check_exists = true)
  return flag, Q(y)
end

is_unit(x::AssociativeAlgebraOrderQuotientElem) = first(is_invertible(x))

function ^(x::AssociativeAlgebraOrderQuotientElem, n::IntegerUnion)
  if n < 0
    return inv(x)^(n isa Integer ? -widen(n) : -n)
  end
  return Base.power_by_squaring(x, n isa Integer ? n : BigInt(n))
end

==(x::AssociativeAlgebraOrderQuotientElem, y::AssociativeAlgebraOrderQuotientElem) =
  parent(x) === parent(y) && x.elem == y.elem
hash(x::AssociativeAlgebraOrderQuotientElem, h::UInt) =
  hash(x.elem, hash(objectid(parent(x)), h))
deepcopy_internal(x::AssociativeAlgebraOrderQuotientElem, dict::IdDict) =
  parent(x)(deepcopy_internal(_quotient_lift(x), dict))

function show(io::IO, Q::AssociativeAlgebraOrderQuotient)
  print(io, "Quotient of ")
  show(io, base_ring(ideal(Q)))
end

show(io::IO, x::AssociativeAlgebraOrderQuotientElem) = show(io, _quotient_lift(x))

@doc raw"""
    finite_ring(Q::AssociativeAlgebraOrderQuotient)

Return a finite ring `R` and an isomorphism from `R` to `Q`. Require the
defining ideal of `Q` to have full rank and the quotient to be finite.
"""
function finite_ring(Q::AssociativeAlgebraOrderQuotient)
  @req is_full_lattice(ideal(Q)) "The defining ideal must have full rank"
  G, from_group, to_group = EmbeddedModules._finite_additive_quotient(Q.projection)
  gs = Hecke.gens(G)
  xs = [AssociativeAlgebraOrderQuotientElem(Q, from_group(g)) for g in gs]
  mult = Hecke.FinGenAbGroupHom[
    hom(G, G, [to_group((x*y).elem) for y in xs]) for x in xs]
  R = Hecke.FiniteRing(G, mult)
  function from_ring(x)
    @req parent(x) === R "The element has a different finite ring"
    return AssociativeAlgebraOrderQuotientElem(Q, from_group(Hecke.data(x)))
  end
  function to_ring(y)
    @req parent(y) === Q "The element has a different quotient ring"
    return Hecke.FiniteRingElem(R, to_group(y.elem))
  end
  R.one = to_ring(one(Q))
  return R, Hecke.map_from_func(R, Q, from_ring, to_ring)
end

@doc raw"""
    unit_group_generators(Q::AssociativeAlgebraOrderQuotient)

Return units of `Q` that generate its multiplicative group. Require the
defining ideal to have full rank and the residue-field arithmetic to be
supported by the finite-algebra algorithms.
"""
function unit_group_generators(Q::AssociativeAlgebraOrderQuotient)
  R, f = finite_ring(Q)
  return elem_type(Q)[f(x) for x in unit_group_generators(R)]
end

@doc raw"""
    K1_generators(Q::AssociativeAlgebraOrderQuotient)

Return units of `Q` whose classes generate the algebraic group `K_1(Q)`.
Use the same quotient rings as `unit_group_generators`.
"""
function K1_generators(Q::AssociativeAlgebraOrderQuotient)
  R, f = finite_ring(Q)
  return elem_type(Q)[f(x) for x in K1_generators(R)]
end

@doc raw"""
    quotient_order(O::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal)

Return the order `O/I` in the quotient of the ambient algebra by the
fraction-field span of `I`, and the projection from `O`. Require a
two-sided ideal of exactly `O` such that `O/I` is torsion-free over the
coefficient ring. Preserve PID and maximal Dedekind coefficient rings.
"""
function quotient_order(O::AssociativeAlgebraOrder,
                        I::AssociativeAlgebraOrderIdeal)
  _check_quotient_ideal(O, I)
  A, R = algebra(O), base_ring(O)
  M, N = underlying_module(O), underlying_module(I)
  # Over the fraction field the coefficient ideals disappear.
  J = Hecke._ideal_from_matrix(A, matrix(EmbeddedModules._basis_data(N));
                              side = :twosided)
  B, g = quo(A, J)
  L = EmbeddedModules.linear_image(M, g.mat; overstructure = B)
  q = _hom_from_ambient_matrix(M, L, g.mat)
  # The kernel on O is the saturation of I in O.
  @req kernel(q) == N "The quotient has coefficient torsion"
  Q = order(B, R, L; check = false)
  return Q, _hom(O, _OrderToOrderMapData(q, Q); check = false)
end

@doc raw"""
    quo(O::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal, p)
    quo(O::AssociativeAlgebraOrder, p)

Return `(B, f)`, where `B` is the residue-field algebra `O/I` and `f` is
its projection from `O`. Require `I` to be a two-sided ideal of exactly
`O` with `p*O` contained in `I`. The two-argument form uses `I = p*O`.
Use a nonzero coefficient prime ideal `p`, or a prime element over a PID.
"""
function quo(O::AssociativeAlgebraOrder,
             I::AssociativeAlgebraOrderIdeal, p)
  _check_quotient_ideal(O, I)
  _, q = quotient_vector_space(underlying_module(O), underlying_module(I), p)
  return _residue_algebra(O, q)
end

function quo(O::AssociativeAlgebraOrder, p)
  _, q = quotient_vector_space(underlying_module(O), p)
  return _residue_algebra(O, q)
end

StructureConstantAlgebra(O::AssociativeAlgebraOrder,
                        I::AssociativeAlgebraOrderIdeal, p) = quo(O, I, p)

function _residue_algebra(O::AssociativeAlgebraOrder, q::EmbeddedModuleMap)
  V = codomain(q)
  F = base_ring(V)
  r = dim(V)
  # Lift the residue basis to actual order elements. In the Dedekind case,
  # the underlying reduction map includes the coefficient ideals.
  b = [O(preimage(q, v); check = false) for v in basis(V)]
  table = Array{elem_type(F), 3}(undef, r, r, r)
  for i in 1:r, j in 1:r
    table[i, j, :] = EmbeddedModules._reduced_coordinates(
      q, elem_in_module(b[i]*b[j]),
    )
  end
  u = EmbeddedModules._reduced_coordinates(q, elem_in_module(one(O)))
  B = StructureConstantAlgebra(F, table, u)
  return B, _hom(O, _OrderReductionMapData(q, B); check = false)
end
