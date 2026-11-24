struct EtaleRayClassGroupMap{G, I, D} <:
       Map{G, I, HeckeMap, EtaleRayClassGroupMap}
  header::Hecke.MapHeader{G, I}
  data::D
end

function _etale_component_field(
    B::AbstractAssociativeAlgebra{<:Hecke.Generic.AbsSimpleFunctionFieldElem})
  dim(B) == 1 || return Hecke._as_field_with_isomorphism(B)
  k = base_ring(B)
  return k, Hecke.map_from_func(B, k, x -> -Hecke.coeff(minpoly(x), 0),
                               a -> a*one(B))
end

function _etale_component_field(B::AbstractAssociativeAlgebra{<:Union{
    Hecke.QQFieldElem, Hecke.NumFieldElem,
    Hecke.Generic.RationalFunctionFieldElem}})
  # The moment curve in a basis meets the finitely many hyperplanes
  # defined by pairs of coinciding embeddings only finitely often.
  k = base_ring(B)
  b = basis(B)
  t = zero(k)
  while true
    a = foldr((x, y) -> x + t*y, b)
    f = minpoly(a)
    degree(f) == dim(B) && return Hecke._as_field_with_isomorphism(B, a, f)
    t = _next_primitive_parameter(k, t)
  end
end

_next_primitive_parameter(k, t) = t + one(k)
_next_primitive_parameter(k::Hecke.Generic.RationalFunctionField, t) =
  iszero(t) ? one(k) : t*gen(k)

@attr Vector{Map{typeof(A)}} function _etale_field_projections(A)
  projections = Map{typeof(A)}[]
  for (B, BtoA) in decompose(A)
    K, BtoK = _etale_component_field(B)
    pi = Hecke.map_from_func(A, K, z -> BtoK(preimage(BtoA, z)),
                            a -> BtoA(preimage(BtoK, a)))
    push!(projections, pi)
  end
  return projections
end

_etale_component_order(R, K) = Hecke.integral_closure(R, K)

function _etale_component_order(R::Hecke.NumFieldOrder,
                                 K::Hecke.RelSimpleNumField)
  O = maximal_order(K)
  @req base_ring(O) === R "The component order has a different coefficient ring"
  return O
end

function _etale_component_ideal(O, pi, I)
  L = coefficient_lattice(I)
  return sum((ideal(O, O(pi(elem_in_algebra(L(x; check = false)))))
              for x in Hecke.gens(underlying_module(I)));
             init = ideal(O, zero(O)))
end

function _component_ray_class_group(I, places; GRH)
  if isnothing(places) || isempty(places)
    return Hecke.ray_class_group(I)
  end
  return Hecke.ray_class_group(I, places; GRH)
end

function _component_ray_class_group(I::Hecke.AbsNumFieldOrderIdeal, places; GRH)
  isnothing(places) && return Hecke.ray_class_group(I; GRH)
  return Hecke.ray_class_group(I, collect(Hecke.InfPlc, places); GRH)
end

_etale_ideal_generators(I) = Hecke.gens(I)
_etale_ideal_generators(I::Hecke.GenOrdIdl) = basis(I)

function _lift_ray_ideal(O, pi, I)
  K = codomain(pi)
  A = algebra(O)
  others = one(A) - preimage(pi, one(K))
  return twosided_ideal(O, [others;
    [preimage(pi, K(x)) for x in _etale_ideal_generators(I)]])
end

function _lift_ray_ideal!(result, O, pi, I)
  Hecke.add_to_key!(result.fac, _lift_ray_ideal(O, pi, I), ZZ(1))
  return nothing
end

function _lift_ray_ideal!(result, O, pi, I::Hecke.FacElem)
  for (J, e) in I
    Hecke.add_to_key!(result.fac, _lift_ray_ideal(O, pi, J), e)
  end
  return nothing
end

function _prime_ray_representatives(f::EtaleRayClassGroupMap, x, bad)
  @req parent(x) === domain(f) "The element belongs to a different ray class group"
  O = Hecke.order(codomain(f))
  R = base_ring(O)
  data = f.data
  y = data.snf_map(x)
  primes = ideal_type(O)[]
  # Milne, Class Field Theory, Theorem V.2.5: every number-field ray
  # class contains infinitely many primes, so a finite set can be avoided.
  # https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=165
  # Other coefficient rings must supply their native prime iterator.
  for (P, pi, p, (_, m)) in zip(data.orders, data.projections,
                                 data.product_projections, data.groups)
    c = p(y)
    iszero(c) && continue
    modulus = _etale_component_ideal(P, pi, data.modulus)
    for q in Hecke.PrimeIdealsSet(P, 1, -1; coprimeto = modulus)
      preimage(m, q) == c || continue
      Q = _lift_ray_ideal(O, pi, q)
      is_coprime(contract(Q, R), bad) || continue
      push!(primes, Q)
      break
    end
  end
  return primes
end

@doc raw"""
    ray_class_group(g::AssociativeAlgebraOrderIdeal;
                    infinite_places = Returns(nothing), GRH = true)

Return the ray class group of the maximal etale order `base_ring(g)` and
a map to factored ideal representatives. Require a full modulus `g` and
ray class arithmetic in each component field. Use `preimage(m, I)` for the
class of an integral ideal of that order coprime to `g`. Factored ideals
with coprime integral factors are also accepted.

The optional function `infinite_places(pi)` takes a projection from the
ambient algebra to a component field and returns places of that field.
Return `nothing` for the finite modulus alone. The component fields and
orders use their native representations.
"""
function Hecke.ray_class_group(g::AssociativeAlgebraOrderIdeal;
                               infinite_places = Returns(nothing),
                               GRH::Bool = true)
  O = base_ring(g)
  A, R = algebra(O), base_ring(O)
  @req is_commutative(A) && is_separable(A) "The ambient algebra must be etale"
  @req is_maximal(O) "The base order must be maximal"
  @req is_full_lattice(g) "The modulus must have full rank"
  projections = _etale_field_projections(A)
  orders = [codomain(pi) === base_ring(A) ? R :
            _etale_component_order(R, codomain(pi)) for pi in projections]
  groups = map(orders, projections) do P, pi
    K = codomain(pi)
    modulus = _etale_component_ideal(P, pi, g)
    places = infinite_places(pi)
    @req isnothing(places) || all(p -> Hecke.number_field(p) === K, places) "Infinite places must belong to the component field"
    return _component_ray_class_group(modulus, places; GRH)
  end
  if isempty(groups)
    G = Hecke.abelian_group(Int[])
    proj = inj = ()
  else
    G, proj, inj = Hecke.biproduct(first.(groups)...)
  end
  S, StoG = Hecke.snf(G)
  ideals = Hecke.FacElemMon(Hecke.IdealSet(O))

  function representative(s)
    x = StoG(s)
    result = ideals()
    for (pi, p, (_, m)) in zip(projections, proj, groups)
      _lift_ray_ideal!(result, O, pi, m(p(x)))
    end
    return result
  end

  function ray_class(I::AssociativeAlgebraOrderIdeal)
    _check_ideal_parents(I, g)
    @req is_full_lattice(I) && is_coprime(I, g) "Require a full ideal coprime to the modulus"
    x = zero(G)
    for (P, pi, j, (_, m)) in zip(orders, projections, inj, groups)
      x += j(preimage(m, _etale_component_ideal(P, pi, I)))
    end
    return preimage(StoG, x)
  end

  function ray_class(I::Hecke.FacElem)
    @req Hecke.order(parent(I)) === O "The ideal belongs to a different order"
    return sum((e*ray_class(J) for (J, e) in I); init = zero(S))
  end

  data = (modulus = g, projections = projections, orders = orders,
          groups = groups, product_projections = proj, snf_map = StoG)
  return S, EtaleRayClassGroupMap(Hecke.MapHeader(S, ideals,
                                               representative, ray_class), data)
end
