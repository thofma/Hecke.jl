@doc raw"""
    locally_free_class_group(O::AssociativeAlgebraOrder; GRH = true)
      -> FinGenAbGroup

Return the locally free class group of `O` in a semisimple algebra.
Require maximal-order, residue-algebra and ray-class arithmetic for
the relevant rings.

With `GRH = false`, certify the number-field class group computations
unconditionally.
"""
function Hecke.locally_free_class_group(O::AssociativeAlgebraOrder;
                                      GRH::Bool = true)
  return first(_locally_free_class_group_data(O; GRH))
end

function _locally_free_class_group_data(O::AssociativeAlgebraOrder; GRH::Bool)
  A = algebra(O)
  # Bley--Boltje, Computation of locally free class groups (2006):
  # https://doi.org/10.1007/11792086_6
  M = maximal_order(O)
  Z, iota = center(M)
  F = conductor(O, M; side = :twosided)
  g = preimage(iota, F)

  _, ZtoA = center(A)
  G, mG = Hecke.ray_class_group(g;
    infinite_places = pi -> _nonsplit_real_places(A, ZtoA, pi), GRH)
  relations = elem_type(G)[]
  if !isone(F)
    # The conductor is already contained in O and stable on both sides.
    FO = AssociativeAlgebraOrderIdeal(O, underlying_module(F);
                                      side = :twosided, check = false)
    Q, q = quo(O, FO)
    C = algebra(Z)
    e = sum((ZtoA(c) for c in Hecke.central_primitive_idempotents(C)
             if c in g); init = zero(A))
    keep = one(A) - e
    for x in K1_generators(Q)
      lift = elem_in_algebra(preimage(q, x))
      # Set the components annihilated in O/F to 1. On the remaining
      # components, a lift of a quotient unit is already invertible.
      adjusted = keep*lift + e
      @assert (adjusted - lift) in F
      nr = normred_over_center(adjusted, ZtoA)
      push!(relations, preimage(mG, twosided_ideal(Z, nr)))
    end
  end
  C, GtoC = quo(G, relations)
  S, StoC = Hecke.snf(C)
  return S, M, F, (mG, GtoC, StoC)
end

# The infinite part of the ray modulus consists of the real places where
# the simple component selected by pi is nonsplit. Reduced norms of its
# invertible elements are positive at those places.
function _nonsplit_real_places(A, ZtoA, pi)
  K = codomain(pi)
  if K isa Union{RationalFunctionField{<:FinFieldElem},
                 AbsSimpleFunctionField{<:FinFieldElem}}
    return InfPlc[]
  end
  places = real_places(K)
  isempty(places) && return places
  e = ZtoA(preimage(pi, one(K)))
  B, BtoA = only((B, f) for (B, f) in decompose(A) if f(one(B)) == e)
  is_commutative(B) && return empty!(places)
  C, CtoB = center(B)
  central_basis = [BtoA(CtoB(c)) for c in basis(C)]
  images = [pi(preimage(ZtoA, z)) for z in central_basis]
  M = basis_matrix(images)
  CtoK = AbsAlgAssToNfAbsMor(C, K, M, inv(M))
  E, _ = __as_algebra_over_center(B, base_ring(B), K, CtoB, CtoK)
  return filter!(p -> !is_split(E, p), places)
end

struct AssociativeAlgebraOrderIdealSet{O <: AssociativeAlgebraOrder}
  order::O
end

Hecke.IdealSet(O::AssociativeAlgebraOrder) =
  AssociativeAlgebraOrderIdealSet(O)
Hecke.order(S::AssociativeAlgebraOrderIdealSet) = S.order
elem_type(::Type{AssociativeAlgebraOrderIdealSet{O}}) where O = ideal_type(O)
parent(I::AssociativeAlgebraOrderIdeal) = Hecke.IdealSet(base_ring(I))
one(S::AssociativeAlgebraOrderIdealSet) = twosided_ideal(S.order, one(S.order))

function show(io::IO, S::AssociativeAlgebraOrderIdealSet)
  print(io, "Ideals of ")
  show(io, Hecke.order(S))
end

struct LocallyFreeClassGroupMap{S, C, O, P, W, I, T} <:
       Map{S, C, HeckeMap, LocallyFreeClassGroupMap}
  domain::S
  codomain::C
  maximal_order::O
  conductor_primes::P
  conductor_idempotents::W
  conductor_modulus::I
  class_maps::T
end

domain(f::LocallyFreeClassGroupMap) = f.domain
codomain(f::LocallyFreeClassGroupMap) = f.codomain

@doc raw"""
    locally_free_class_group_with_map(O::AssociativeAlgebraOrder; GRH = true)

Return the locally free class group of `O` and a map sending full, locally
free right ideals or fractional right lattices in `algebra(O)` to their
classes. Use the same coefficient rings as `locally_free_class_group`.
Use `preimage(f, x)` to obtain an integral locally free right ideal in
the stable class `x`. This requires prime representatives in each
component ray class group and maximal right ideals in the residue algebras.
"""
function locally_free_class_group_with_map(
    O::AssociativeAlgebraOrder; check::Bool = true, GRH::Bool = true)
  # Keep accepting the old check keyword, which tested the group-ring
  # hypothesis. The class map now supports general orders.
  C, M, F, maps = _locally_free_class_group_data(O; GRH)
  R = base_ring(O)
  primes = if isone(F)
    ideal_type(R)[]
  else
    first.(collect(_primary_moduli(F)))
  end
  weights = isempty(primes) ? elem_type(R)[] : idempotents(primes)
  modulus = prod(primes; init = ideal(R, one(R)))
  return C, LocallyFreeClassGroupMap(Hecke.IdealSet(O), C, M, primes,
                                    weights, modulus, maps)
end

function image(f::LocallyFreeClassGroupMap, I::AssociativeAlgebraOrderIdeal)
  @req base_ring(I) === Hecke.order(domain(f)) "The ideal belongs to a different order"
  return image(f, underlying_lattice(I))
end

function image(f::LocallyFreeClassGroupMap, L::AssociativeAlgebraLattice)
  O = Hecke.order(domain(f))
  @req base_ring(L) === O "The lattice has a different acting order"
  @req ambient_space(L) === algebra(O) "The lattice has a different ambient algebra"
  @req is_right_ideal(L) "The lattice must have a right order action"
  @req is_full_lattice(L) "The lattice must have full rank"
  I = _coprime_right_ideal(O, L, f.conductor_primes, f.conductor_idempotents,
                           f.conductor_modulus)
  # The extension agrees with the maximal order at the modulus primes.
  # The norm ideal therefore represents the ray class without a correction.
  N = normred_over_center(I*f.maximal_order)
  mG, GtoC, StoC = f.class_maps
  return preimage(StoC, GtoC(preimage(mG, N)))
end

function preimage(f::LocallyFreeClassGroupMap, x::Hecke.FinGenAbGroupElem)
  @req parent(x) === codomain(f) "The element belongs to a different class group"
  O = Hecke.order(domain(f))
  M = f.maximal_order
  _, iota = center(M)
  mG, GtoC, StoC = f.class_maps
  c = preimage(GtoC, StoC(x))
  # The index in the reduced-trace dual is the discriminant ideal.
  # Avoid it and the coefficient primes under the conductor so each
  # selected residue factor is a matrix algebra and O agrees with M there.
  d = module_index(underlying_lattice(M), coefficient_lattice(trace_dual(M)))
  bad = f.conductor_modulus*d
  J = right_ideal(M, one(M))
  for P in _prime_ray_representatives(mG, c, bad)
    p = contract(P, base_ring(O))
    PM = twosided_ideal(M, image(iota, coefficient_lattice(P))*M;
                          check = false)
    H = maximal_integral_ideal_containing(PM, p, :right)
    # A maximal right ideal in a split maximal order has norm P.
    # Distinct center components give disjoint supports, so intersection
    # combines these norms. Contraction is O at the conductor primes.
    J = intersect(J, H)
  end
  return contract(J, O)
end

function _coprime_right_ideal(O, L, primes, weights, modulus)
  U = underlying_lattice(O)
  C = coefficient_lattice(L)
  if issubset(C, U) && all(p -> is_equal_locally(C, U, p), primes)
    return right_ideal(O, L; check = false)
  end
  if isempty(primes)
    d = first(Iterators.filter(!iszero, Hecke.gens(denominator_ideal(L, O))))
    return right_ideal(O, d*L; check = false)
  end

  # Bley--Hofmann--Johnston, Proposition 6.8 (on the opposite side):
  # https://arxiv.org/pdf/2202.03526#page=13
  # Choose a in D = {a : a*L is contained in O} with a*x_p = 1 mod p*O
  # for each local generator x_p. This gives (a*L)_p = O_p.
  D = colon(U, C; side = :left)
  a = zero(D)
  for (p, e) in zip(primes, weights)
    # Use a generator in L so multiplication by x sends all of D into O.
    x = Hecke.locally_free_basis(O, L, p)
    m = multiplication_map(D, U, x; side = :right)
    f, redD, redO = quotient_vector_space(m, p)
    v = preimage(f, redO(elem_in_lattice(one(O))))
    b = preimage(redD, v)
    # The weight is 1 at p and 0 at the other conductor primes.
    a += e*b
  end
  # Reduction modulo the product of the conductor primes times D preserves
  # the local congruences.
  a = Hecke._small_lift(a, modulus, L)
  return right_ideal(O, elem_in_algebra(a)*L; check = false)
end
