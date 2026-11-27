struct EtaleRayClassGroupMap{I, M, D, F} <:
       Map{FinGenAbGroup, I, SetMap, EtaleRayClassGroupMap}
  codomain::I
  modulus::M
  decomposition::D
  component_maps::Vector{F}
  product_projections::Vector{FinGenAbGroupHom}
  product_injections::Vector{FinGenAbGroupHom}
  snf_map::FinGenAbGroupHom
end

domain(f::EtaleRayClassGroupMap) = domain(f.snf_map)
codomain(f::EtaleRayClassGroupMap) = f.codomain

(f::EtaleRayClassGroupMap)(s::FinGenAbGroupElem) = image(f, s)

function image(f::EtaleRayClassGroupMap, s::FinGenAbGroupElem)
  @req parent(s) === domain(f) "The element belongs to a different ray class group"
  isempty(f.component_maps) && return codomain(f)()
  x = f.snf_map(s)
  D = f.decomposition
  values = [FacElemMon(IdealSet(P))()*m(p(x))
            for (P, p, m) in zip(components(D), f.product_projections,
                                  f.component_maps)]
  return assemble(D, values)
end

function preimage(f::EtaleRayClassGroupMap, I::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, f.modulus)
  @req is_full_lattice(I) && is_coprime(I, f.modulus) "Require a full ideal coprime to the modulus"
  x = zero(codomain(f.snf_map))
  D = f.decomposition
  for (i, j, m) in zip(eachindex(components(D)), f.product_injections,
                        f.component_maps)
    x += j(preimage(m, image(projection(D, i), I)))
  end
  return preimage(f.snf_map, x)
end

function preimage(f::EtaleRayClassGroupMap, I::FacElem)
  O = order_of(codomain(f))
  @req order_of(parent(I)) === O "The ideal belongs to a different order"
  return sum((e*preimage(f, J) for (J, e) in I); init = zero(domain(f)))
end

function _component_ray_class_group(I, places; GRH)
  if isnothing(places) || isempty(places)
    return ray_class_group(I)
  end
  return ray_class_group(I, places; GRH)
end

function _component_ray_class_group(I::AbsNumFieldOrderIdeal, places; GRH)
  isnothing(places) && return ray_class_group(I; GRH)
  return ray_class_group(I, collect(InfPlc, places); GRH)
end

function _prime_ray_representatives(f::EtaleRayClassGroupMap, x, bad)
  @req parent(x) === domain(f) "The element belongs to a different ray class group"
  O = order_of(codomain(f))
  R = base_ring(O)
  D = f.decomposition
  y = f.snf_map(x)
  primes = ideal_type(O)[]
  # Milne, Class Field Theory, Theorem V.2.5: every number-field ray
  # class contains infinitely many primes, so a finite set can be avoided.
  # https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=165
  # Other coefficient rings must supply their native prime iterator.
  for (i, p, m) in zip(eachindex(components(D)), f.product_projections,
                        f.component_maps)
    P, pi = components(D)[i], projection(D, i)
    c = p(y)
    iszero(c) && continue
    modulus = image(pi, f.modulus)
    for q in PrimeIdealsSet(P, 1, -1; coprimeto = modulus)
      preimage(m, q) == c || continue
      Q = preimage(pi, q)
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
function ray_class_group(g::AssociativeAlgebraOrderIdeal;
                         infinite_places = Returns(nothing),
                         GRH::Bool = true)
  O = base_ring(g)
  A = algebra(O)
  @req is_commutative(A) && is_separable(A) "The ambient algebra must be etale"
  @req is_maximal(O) "The base order must be maximal"
  @req is_full_lattice(g) "The modulus must have full rank"
  D = product_decomposition(O)
  component_maps = map(eachindex(components(D))) do i
    pi = projection(D.algebra_decomposition, i)
    K = codomain(pi)
    modulus = image(projection(D, i), g)
    places = infinite_places(pi)
    @req isnothing(places) || all(p -> number_field(p) === K, places) "Infinite places must belong to the component field"
    _, m = _component_ray_class_group(modulus, places; GRH)
    return m
  end
  component_groups = FinGenAbGroup[domain(m) for m in component_maps]
  G, proj, inj = biproduct(component_groups)::Tuple{
    FinGenAbGroup, Vector{FinGenAbGroupHom},
    Vector{FinGenAbGroupHom}}
  S, StoG = snf(G)
  ideals = FacElemMon(IdealSet(O))
  return S, EtaleRayClassGroupMap(ideals, g, D, component_maps, proj, inj, StoG)
end
