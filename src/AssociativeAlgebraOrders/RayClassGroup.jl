struct EtaleRayClassGroupMap{G, I, D} <:
       Map{G, I, HeckeMap, EtaleRayClassGroupMap}
  header::Hecke.MapHeader{G, I}
  data::D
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

function _prime_ray_representatives(f::EtaleRayClassGroupMap, x, bad)
  @req parent(x) === domain(f) "The element belongs to a different ray class group"
  O = Hecke.order(codomain(f))
  R = base_ring(O)
  data = f.data
  D = data.decomposition
  y = data.snf_map(x)
  primes = ideal_type(O)[]
  # Milne, Class Field Theory, Theorem V.2.5: every number-field ray
  # class contains infinitely many primes, so a finite set can be avoided.
  # https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=165
  # Other coefficient rings must supply their native prime iterator.
  for (i, p, (_, m)) in zip(eachindex(components(D)),
                             data.product_projections, data.groups)
    P, pi = components(D)[i], projection(D, i)
    c = p(y)
    iszero(c) && continue
    modulus = image(pi, data.modulus)
    for q in Hecke.PrimeIdealsSet(P, 1, -1; coprimeto = modulus)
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
function Hecke.ray_class_group(g::AssociativeAlgebraOrderIdeal;
                               infinite_places = Returns(nothing),
                               GRH::Bool = true)
  O = base_ring(g)
  A = algebra(O)
  @req is_commutative(A) && is_separable(A) "The ambient algebra must be etale"
  @req is_maximal(O) "The base order must be maximal"
  @req is_full_lattice(g) "The modulus must have full rank"
  D = product_decomposition(O)
  groups = map(eachindex(components(D))) do i
    pi = projection(D.algebra_decomposition, i)
    K = codomain(pi)
    modulus = image(projection(D, i), g)
    places = infinite_places(pi)
    @req isnothing(places) || all(p -> Hecke.number_field(p) === K, places) "Infinite places must belong to the component field"
    return _component_ray_class_group(modulus, places; GRH)
  end
  component_groups = Hecke.FinGenAbGroup[first(t) for t in groups]
  G, proj, inj = Hecke.biproduct(component_groups)::Tuple{
    Hecke.FinGenAbGroup, Vector{Hecke.FinGenAbGroupHom},
    Vector{Hecke.FinGenAbGroupHom}}
  S, StoG = Hecke.snf(G)
  ideals = Hecke.FacElemMon(Hecke.IdealSet(O))

  function representative(s)
    x = StoG(s)
    isempty(groups) && return ideals()
    values = [Hecke.FacElemMon(Hecke.IdealSet(P))()*m(p(x))
              for (P, p, (_, m)) in zip(components(D), proj, groups)]
    return assemble(D, values)
  end

  function ray_class(I::AssociativeAlgebraOrderIdeal)
    _check_ideal_parents(I, g)
    @req is_full_lattice(I) && is_coprime(I, g) "Require a full ideal coprime to the modulus"
    x = zero(G)
    for (i, j, (_, m)) in zip(eachindex(components(D)), inj, groups)
      x += j(preimage(m, image(projection(D, i), I)))
    end
    return preimage(StoG, x)
  end

  function ray_class(I::Hecke.FacElem)
    @req Hecke.order(parent(I)) === O "The ideal belongs to a different order"
    return sum((e*ray_class(J) for (J, e) in I); init = zero(S))
  end

  data = (modulus = g, decomposition = D,
          groups = groups, product_projections = proj, snf_map = StoG)
  return S, EtaleRayClassGroupMap(Hecke.MapHeader(S, ideals,
                                               representative, ray_class), data)
end
