struct DivisorClassGroupMap{D <: Divisor, I <: GenOrdIdl}
  factor_base::Vector{D}
  indices::Dict{I, Int}
  # Minimum degree of a place above infinity, over the exact constant field.
  min_infinite_place_degree::Int
  projection::FinGenAbGroupHom
  smith::FinGenAbGroupHom
end

domain(m::DivisorClassGroupMap) = domain(m.smith)

@attr Vector{GenOrdIdl{Generic.AbsSimpleFunctionField{T, U}, KInftyRing{T, U}}} function
_infinite_places(F::Generic.AbsSimpleFunctionField{T, U}) where {T, U}
  Oinf = infinite_maximal_order(F)
  return [P for (P, _) in prime_decomposition(Oinf, gen(base_ring(Oinf)))]
end

# The first entry is a place of smallest degree above infinity. The degrees
# here and in the search are relative to the exact constant field.
function _divisor_class_factor_base(F, g, m0)
  infinite = copy(_infinite_places(F))
  degrees_at_infinity = [divexact(degree(P), m0) for P in infinite]
  i = argmin(degrees_at_infinity)
  infinite[1], infinite[i] = infinite[i], infinite[1]
  degrees_at_infinity[1], degrees_at_infinity[i] =
    degrees_at_infinity[i], degrees_at_infinity[1]

  bound = m0 * (g + degrees_at_infinity[1] - 1)
  Ofin = finite_maximal_order(F)
  kx = base_ring(Ofin)
  finite = ideal_type(typeof(Ofin))[]
  finite_degrees = Int[]
  for e in 1:bound, p in _enumerate_monic_irreducibles(kx, e)
    for (P, _) in prime_decomposition(Ofin, p, div(bound, e))
      push!(finite, P)
      push!(finite_degrees, divexact(e * degree(P), m0))
    end
  end
  return vcat(infinite, finite), vcat(degrees_at_infinity, finite_degrees)
end

function _factor_base_coordinates(D, indices)
  v = zeros(ZZRingElem, length(indices))
  for (P, e) in support(D)
    iszero(e) && continue
    i = get(indices, P, 0)
    iszero(i) && return nothing
    v[i] = e
  end
  return v
end

function _factor_base_divisor(F, factor_base, v)
  D = trivial_divisor(F)
  for i in eachindex(factor_base)
    # Fractional ideal powering negates negative Int exponents.
    e = Int(v[i])
    e == typemin(Int) && throw(OverflowError("Divisor exponent is too small"))
    iszero(e) || (D += e * factor_base[i])
  end
  return D
end

function _reduce_divisor_class(D, m::DivisorClassGroupMap)
  F = function_field(D)
  A = first(m.factor_base)
  @req F === function_field(A) "Divisor belongs to a different function field"
  g = genus(F)
  d = divexact(degree(D), constant_field_degree(F))
  n = Int(cld(ZZ(g) - d, m.min_infinite_place_degree))
  B = D + n * A
  # Riemann-Roch guarantees a nonzero section since g <= d(B) < g + d(A).
  # See Stichtenoth, Algebraic Function Fields and Codes, Theorem 1.5.15.
  f = first(riemann_roch_space(B))
  v = _factor_base_coordinates(B + divisor(f), m.indices)
  @assert v !== nothing
  v[1] -= n
  return v, f
end

function preimage(m::DivisorClassGroupMap, D::Divisor)
  v, _ = _reduce_divisor_class(D, m)
  V = domain(m.projection)
  return preimage(m.smith, m.projection(V(v)))
end

function (m::DivisorClassGroupMap)(c::FinGenAbGroupElem)
  @req parent(c) === domain(m) "Element belongs to a different class group"
  v = preimage(m.projection, m.smith(c))
  return _factor_base_divisor(function_field(first(m.factor_base)),
                             m.factor_base, v)
end

# Append places in nondecreasing index order to visit every effective divisor of
# the requested degree once. The visitor can return a certified presentation.
function _visit_factor_base_divisors(visit, factor_base, degrees, B, d, start)
  iszero(d) && return visit(B)
  for i in start:length(factor_base)
    degrees[i] > d && continue
    result = _visit_factor_base_divisors(visit, factor_base, degrees,
                                         B + factor_base[i], d - degrees[i], i)
    result === nothing || return result
  end
  return nothing
end

function _certify_divisor_class_group(V, relations, h)
  Q, projection = quo(V, relations, false)
  G, smith = snf(Q)
  torsion_free_rank(G) == 1 || return nothing
  torsion_order = prod(filter(!iszero, elementary_divisors(G)); init = ZZ(1))
  torsion_order == h || return nothing
  # The factor base generates Pic(F), and all rows are principal. The resulting
  # surjection onto Pic(F) is an isomorphism by rank and torsion order.
  return G, projection, smith
end

function _divisor_class_presentation(F, factor_base, degrees, indices)
  r = length(factor_base)
  V = free_abelian_group(r)
  # L(1) is the class number over the exact constants (Stichtenoth,
  # Algebraic Function Fields and Codes, Theorem 5.1.15).
  h = L_polynomial(F)(1)
  relations = zero_matrix(ZZ, 0, r)
  result = _certify_divisor_class_group(V, relations, h)
  result === nothing || return result

  # After row HNF the first r rows span all the relations collected so far.
  relations = zero_matrix(ZZ, r + 32, r)
  next_row = r + 1
  k = defining_constant_field(F)
  # The search reaches every relation at the degree of its pole divisor.
  for d in Iterators.countfrom(1)
    result = _visit_factor_base_divisors(factor_base, degrees,
                                        trivial_divisor(F), d, 1) do B
      basis = riemann_roch_space(B)
      for c in enumerate_lines(k, length(basis))
        f = sum(c[i] * basis[i] for i in eachindex(basis))
        v = _factor_base_coordinates(divisor(f), indices)
        v === nothing && continue
        all(iszero, v) && continue
        for j in 1:r
          relations[next_row, j] = v[j]
        end
        next_row += 1
        if next_row > nrows(relations)
          Nemo.hnf!(relations)
          next_row = r + 1
          certified = _certify_divisor_class_group(V, relations, h)
          certified === nothing || return certified
        end
      end
      return nothing
    end
    result === nothing || return result
    if next_row > r + 1
      Nemo.hnf!(relations)
      next_row = r + 1
      result = _certify_divisor_class_group(V, relations, h)
      result === nothing || return result
    end
  end
end

@doc raw"""
    _divisor_class_group(F::Generic.AbsSimpleFunctionField{<:FinFieldElem})

Return the full divisor class group of the finite separable extension
$F/k(x)$, including its free degree component, and a map from classes to
representative divisors. Use preimage(m, D) to compute the class of D.
The divisor degrees in the algorithm are measured over the exact constants.
"""
@attr Tuple{FinGenAbGroup, DivisorClassGroupMap} function _divisor_class_group(
  F::Generic.AbsSimpleFunctionField{<:FinFieldElem}
)
  @req _is_separable(F) "Currently assumes separable extension"
  primes, degrees = _divisor_class_factor_base(F, genus(F),
                                              constant_field_degree(F))
  factor_base = divisor.(primes)
  indices = Dict{eltype(primes), Int}(P => i for (i, P) in enumerate(primes))
  G, projection, smith = _divisor_class_presentation(F, factor_base, degrees,
                                                    indices)
  return G, DivisorClassGroupMap(factor_base, indices, first(degrees),
                                projection, smith)
end
