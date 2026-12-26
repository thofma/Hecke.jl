module Amitsur

using ..Hecke
using LinearAlgebra: dot
import ..Hecke: @hassert, @req, AbstractAssociativeAlgebra,
  AbstractAssociativeAlgebraElem, NumFieldElem, powers

struct PairComponent{P <: PolyRingElem, T <: NumFieldElem}
  modulus::P
  z::T
end

struct TripleComponent{T <: NumFieldElem, E, YZ, XY}
  outer::Int
  x::T
  y::T
  z::T
  embed::E
  yz::YZ
  xy::XY
end

# Rows give the coordinates of u^i * v * u^j in the input algebra,
# with i varying fastest and both exponents starting at zero.
function basis_change(u_powers, v)
  left = [x * v for x in u_powers]
  return basis_matrix([x * z for z in u_powers for x in left])
end

# A is a central simple algebra over a number field or QQ.
function splitting_data(A::AbstractAssociativeAlgebra)
  d = dim(A)
  n = isqrt(d)
  @hassert :Amitsur n^2 == d

  # The discriminant of the reduced characteristic polynomial and the basis
  # determinant have degree at most d in the sampled coefficients.
  radius = 1
  u = rand(A, -radius:radius)
  g = minpoly(u)
  while degree(g) != n || !is_separable(g)
    radius < d && (radius += 1)
    u = rand(A, -radius:radius)
    g = minpoly(u)
  end

  radius = 1
  B = basis(A)
  u_powers = powers(u, n - 1)
  v = dot(rand(-radius:radius, d), B)
  to_A = basis_change(u_powers, v)
  while iszero(det(to_A))
    radius < d && (radius += 1)
    v = dot(rand(-radius:radius, d), B)
    to_A = basis_change(u_powers, v)
  end
  return (; u, v, g, to_A)
end

function cocycle_coefficients(F::StructureConstantAlgebra,
                              u::AbstractAssociativeAlgebraElem,
                              v::AbstractAssociativeAlgebraElem;
                              to_A = nothing)
  n = dim(F)
  K = base_ring(F)
  u_powers = powers(u, n - 1)
  to_A = isnothing(to_A) ? basis_change(u_powers, v) : to_A
  from_A = inv(to_A)
  G = trace_matrix(F)

  # Trace over the middle factor of c * (1 tensor u^(i-1) tensor 1)
  # equals the preimage of v * u^(i-1) * v under the basis change.
  # Solving against G expresses c in the middle power basis.
  traces = basis_matrix([v * y * v for y in u_powers]) * from_A
  C = solve(G, traces; side = :right)
  c = [matrix(K, [C[y, x + (z - 1) * n] for x in 1:n, z in 1:n])
       for y in 1:n]
  return c, from_A, G
end

function splitting_map(A::AbstractAssociativeAlgebra,
                       u::AbstractAssociativeAlgebraElem,
                       from_A::MatElem, B::MatElem, G::MatElem)
  K = base_ring(A)
  n = nrows(B)
  M = matrix_algebra(K, n)
  # G is the Gram matrix of the trace pairing in the power basis.
  # Multiplication by u acts on column coordinates by U. The operator
  # associated to b has matrix BG, so u^i * v * u^j maps to U^i * BG * U^j.
  U = transpose(representation_matrix(u))
  u_powers = powers(U, n - 1)
  BG = B * G
  left = [x * BG for x in u_powers]
  images = [M(x * z) for z in u_powers for x in left]
  H = from_A * basis_matrix(images)
  h = hom(A, M, H, inv(H); check = false)
  @hassert :Amitsur h(one(A)) == one(M)
  return h
end

function adjoin_root(f::PolyRingElem, name)
  if degree(f) == 1
    return base_ring(f), -coeff(f, 0) / coeff(f, 1)
  end
  return number_field(f, name; check = false, cached = false)
end

# For F = k[t]/(g), fix x first, then factor g(z) over each field k[x].
# Each factor contributes a separate component, including linear factors.
function pair_components(g::PolyRingElem)
  @req (degree(g) > 0 && is_monic(g) && is_separable(g)) "Require monic separable input"
  k = base_ring(g)
  factors = [f for (f, _) in factor(g)]
  components = PairComponent[]
  rows = map(factors) do f
    K, x = number_field(f, "x"; check = false, cached = false)
    gK = change_base_ring(K, g)
    zs = [h for (h, _) in factor(gK)]
    start = length(components) + 1
    for h in zs
      _, z = adjoin_root(h, "z")
      push!(components, PairComponent(h, z))
    end
    return (x = x, from_base = hom(k, K), g = gK,
            indices = start:length(components), crt = crt_env(zs))
  end
  return (; g, factors, rows, components, crt = crt_env(factors))
end

# Entry (i, j) is the coefficient of x^(i-1) * z^(j-1).
function project_pair(pairs, B::MatElem)
  R = parent(pairs.g)
  values = NumFieldElem[]
  cols = [R([B[i, j] for i in 1:nrows(B)]) for j in 1:ncols(B)]
  for row in pairs.rows
    q = parent(row.g)([evaluate(a, row.x) for a in cols])
    for i in row.indices
      push!(values, evaluate(q, pairs.components[i].z))
    end
  end
  return values
end

function reconstruct_pair(pairs, values::AbstractVector)
  @req length(values) == length(pairs.components) "Require one value per component"
  # Recombine in z over each x-component, then recombine each coefficient in x.
  r = map(pairs.rows) do row
    R = parent(row.g)
    K = parent(row.x)
    residues = [parent(values[i]) === K ? R(values[i]) : R(coordinates(values[i]))
                for i in row.indices]
    return crt(residues, row.crt)
  end
  R = parent(pairs.g)
  n = degree(pairs.g)
  cols = [crt([R(coordinates(coeff(q, j))) for q in r], pairs.crt) for j in 0:n-1]
  return matrix(base_ring(R), [coeff(q, i) for i in 0:n-1, q in cols])
end

function pair_embedding(pairs, row, from_row, z::NumFieldElem)
  i = first(i for i in row.indices
            if iszero(evaluate(map_coefficients(from_row, pairs.components[i].modulus), z)))
  L = parent(pairs.components[i].z)
  M = parent(z)
  embedding = L === parent(row.x) ? from_row : hom(L, M, from_row, z; check = false)
  return (index = i, map = embedding)
end

# Over the (x,z) component L, the middle algebra is L[y]/(g).
function triple_components(pairs)
  k = base_ring(pairs.g)
  points = TripleComponent[]
  for row in pairs.rows
    K = parent(row.x)
    for i in row.indices
      z = pairs.components[i].z
      L = parent(z)
      to_L = K === L ? id_hom(K) : hom(K, L)
      # When the second factor is linear we already have the factors over L.
      factors = K === L ? (pairs.components[j].modulus for j in row.indices) :
                (f for (f, _) in factor(change_base_ring(L, row.g)))
      for f in factors
        M, y = adjoin_root(f, "y")
        outer = L === M ? id_hom(L) : hom(L, M)
        from_row = to_L * outer
        from_base = row.from_base * from_row
        x, zM = from_row(row.x), outer(z)

        # Locate the components for the two other faces and cache their maps.
        iy = first(j for j in eachindex(pairs.factors)
                   if iszero(evaluate(map_coefficients(from_base, pairs.factors[j]), y)))
        yrow = pairs.rows[iy]
        Ky = parent(yrow.x)
        from_y = k === QQ ? hom(Ky, M, y; check = false) :
                 hom(Ky, M, from_base, y; check = false)
        yz = pair_embedding(pairs, yrow, from_y, zM)
        xy = pair_embedding(pairs, row, from_row, y)
        push!(points, TripleComponent(i, x, y, zM, outer, yz, xy))
      end
    end
  end
  return points
end

function cocycle_values(pairs, points, c_coeffs)
  coeffs = [project_pair(pairs, B) for B in c_coeffs]
  polys = [polynomial(parent(p.z), [a[i] for a in coeffs], "y")
           for (i, p) in enumerate(pairs.components)]
  return [evaluate(polys[p.outer], p.y) for p in points]
end

# The three faces are ordered (y,z), (x,z), (x,y).
function face_values(points, b)
  return [(p.yz.map(b[p.yz.index]), p.embed(b[p.outer]), p.xy.map(b[p.xy.index]))
          for p in points]
end

# Take all primes above the selected rational primes. This includes the
# needed ramification, class group generators and cocycle support over k.
function splitting_primes(abs_to_F, abs_to_triple, c)
  ps = ZZRingElem[]
  for m in abs_to_F
    O = lll(maximal_order(domain(m)))
    append!(ps, ramified_primes(O))
    C, mC = class_group(O)
    class_number = order(C)
    isone(class_number) && continue

    classes = elem_type(C)[]
    subgroup_order = ZZ(1)
    for P in PrimeIdealsSet(O, 2, -1)
      push!(classes, preimage(mC, P))
      H, _ = sub(C, classes, false)
      new_order = order(H)
      if new_order > subgroup_order
        push!(ps, minimum(P))
        subgroup_order = new_order
        subgroup_order == class_number && break
      else
        pop!(classes)
      end
    end
    @assert subgroup_order == class_number
  end
  for (m, value) in zip(abs_to_triple, c)
    O = lll(maximal_order(domain(m)))
    append!(ps, minimum.(support(preimage(m, value), O)))
  end
  return unique!(ps)
end

function component_sunit_group(abs_to_component, lp)
  component_groups = map(abs_to_component) do m
    O = lll(maximal_order(domain(m)))
    if isempty(lp)
      return unit_group_fac_elem(O)
    end
    primes = [P for p in lp for P in prime_ideals_over(O, p)]
    return sunit_group_fac_elem(primes)
  end
  G, to_component_group, from_component_group =
    biproduct(first.(component_groups)...)
  unit_maps = last.(component_groups)

  function logg(values)
    @req length(values) == length(unit_maps) "Require one value per component"
    return sum(eachindex(values)) do i
      a = preimage(abs_to_component[i], values[i])
      return from_component_group[i](preimage(unit_maps[i], FacElem(a)))
    end
  end

  function expp(y)
    return map(eachindex(unit_maps)) do i
      a = evaluate(unit_maps[i](to_component_group[i](y)))
      return abs_to_component[i](a)
    end
  end

  return G, expp, logg
end

function solve_coboundary(pairs, points, c)
  abs_to_F = [last(absolute_simple_field(parent(row.x))) for row in pairs.rows]
  abs_to_pair = [last(absolute_simple_field(parent(p.z))) for p in pairs.components]
  abs_to_triple = [last(absolute_simple_field(parent(p.y))) for p in points]
  lp = splitting_primes(abs_to_F, abs_to_triple, c)
  SF2, SF2exp, _ = component_sunit_group(abs_to_pair, lp)
  SF3, _, SF3log = component_sunit_group(abs_to_triple, lp)

  # Keep the coboundary calculation entirely in component coordinates.
  delta(b) = [yz * xy / xz for (yz, xz, xy) in face_values(points, b)]
  imgs = elem_type(SF3)[SF3log(delta(SF2exp(a))) for a in gens(SF2)]
  fl, bb = has_preimage_with_preimage(hom(SF2, SF3, imgs), SF3log(c))
  fl || error("Could not find an S-unit coboundary for a split algebra")
  b = SF2exp(bb)
  delta(b) == c || error("Invalid solution of the Amitsur coboundary equation")
  return b
end

# A is known to split. The optional data supplies the sampled
# generator and basis change, for instance for a fixed choice in tests.
function split_with_map(A::AbstractAssociativeAlgebra, data = splitting_data(A))
  F = structure_constant_algebra(data.g)
  n = dim(F)
  u = n == 1 ? -coeff(data.g, 0) * one(F) : F[2]
  c_coeffs, from_A, G = cocycle_coefficients(F, data.u, data.v; to_A = data.to_A)
  pairs = pair_components(data.g)
  points = triple_components(pairs)
  c = cocycle_values(pairs, points, c_coeffs)
  b = solve_coboundary(pairs, points, c)
  return true, splitting_map(A, u, from_A, reconstruct_pair(pairs, b), G)
end

end # module Amitsur

@doc raw"""
    is_split_with_map(A::Union{StructureConstantAlgebra, QuaternionAlgebra, MatAlgebra})

Determine whether the unital central simple algebra `A` over the rationals
or a number field `K` is split. If it is, return `(true, f)` with an
isomorphism from `A` to a full matrix algebra over `K`. Otherwise, return
`(false, f)` with the zero map to that matrix algebra.

Uses the algorithm of [KM25](@cite) to construct the isomorphism.
"""
function is_split_with_map(
  A::Union{StructureConstantAlgebra{T}, QuaternionAlgebra{T}, MatAlgebra{T}},
) where {T <: Union{QQFieldElem, NumFieldElem}}
  @req dim(A) > 0 && has_one(A) "Require a nonzero unital algebra"

  # These two cases are already known to be central simple.
  if A isa MatAlgebra && is_canonical(A)
    return true, id_hom(A)
  end
  if dim(A) == 1
    K = base_ring(A)
    M = matrix_algebra(K, 1)
    c = coeff(one(A), 1)
    return true, hom(A, M, matrix(K, 1, 1, [inv(c)]), matrix(K, 1, 1, [c]);
                     check = false)
  end

  @req is_simple(A) "Require a simple algebra"
  @req is_central(A) "Require a central algebra"

  # Decide splitting independently of the S-unit computation. For other
  # number field presentations, transport only the decision to an absolute
  # simple field, keeping the splitting map over the original base.
  B = A
  if !(T <: Union{QQFieldElem, AbsSimpleNumFieldElem})
    L, _, to_L = _absolute_simple_field_internal(base_ring(A))
    mt = map(to_L, multiplication_table(A; copy = false))
    B = StructureConstantAlgebra(L, mt, map(to_L, coefficients(one(A)));
                                 check = false)
  end
  if !is_split(B)
    K = base_ring(A)
    M = matrix_algebra(K, isqrt(dim(A)))
    return false, hom(A, M, zero_matrix(K, dim(A), dim(A)); check = false)
  end
  return Amitsur.split_with_map(A)
end
