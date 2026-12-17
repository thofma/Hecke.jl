################################################################################
#
#  Local factor of lattices at dyadic unramified primes, apres S. Cho.
#
################################################################################

function _local_factor_cho(L, p)
  @assert is_dyadic(p) && ramification_index(p) == 1
  m = rank(L)
  R = base_ring(L)
  K = nf(R)
  _, G, S = jordan_decomposition(L, p)
  k, h = residue_field(R, p)
  hext = extend(h, K)
  V = Tuple{eltype(S), dense_matrix_type(k)}[]

  for s in S
    AG = diagonal_matrix(eltype(G)[2^(S[j] < s ? 2*(s - S[j]) : 0) * G[j] for j in 1:length(G)])
    B = kernel(matrix(k, nrows(AG), 1, [hext(d//K(2)^s) for d in diagonal(AG)]), side = :left)
    @assert all(is_square(x)[1] for x in B)
    B = map_entries(sqrt, B)
    BK = map_entries(x -> hext\x, B)
    _Q = 1//K(2)^(s + 1) * BK * AG * transpose(BK)
    for i in 1:ncols(_Q)
      for j in 1:ncols(_Q)
        if i > j
          _Q[i, j] = 0
        elseif i < j
          _Q[i, j] *= 2
        end
      end
    end

    Q = map_entries(hext, _Q)

    BB = dense_matrix_type(k)[]
    for i in 1:nrows(B)
      b = zero_matrix(k, 1, nrows(B))
      b[1, i] = 1
      push!(BB, b)
    end

    @assert matrix(k, length(BB), length(BB), [ (b * Q * transpose(c))[1, 1] + (c * Q * transpose(b))[1, 1] for b in BB, c in BB]) == Q + transpose(Q)

    N = kernel(Q + transpose(Q), side = :left)
    ok = is_diagonal(N * Q * transpose(N))
    @assert ok
    D = diagonal(N * Q * transpose(N))

    @assert ok
    rad = kernel(matrix(k, length(D), 1, D), side = :left)

    rad = rad * N

    VV = vector_space(k, nrows(B))

    SS, mSS = sub(VV, elem_type(VV)[ VV(elem_type(k)[rad[i, j] for j in 1:ncols(rad)]) for i in 1:nrows(rad)])
    W, g = quo(VV, SS)::Tuple{Generic.QuotientModule{elem_type(k)}, Generic.ModuleHomomorphism{elem_type(k)}}
    @assert length(rels(W)) == 0

    if ngens(W) == 0
      push!(V, (s, zero_matrix(k, 0, 0)))
    else
      BBelts = elem_type(k)[]
      for w in gens(W)
        _w = preimage(g, w)::elem_type(VV)
        for j in 1:rank(VV)
          push!(BBelts, _w[j])
        end
      end
      BBB = matrix(k, ngens(W), ncols(Q), BBelts)
      push!(V, (s, BBB * Q * transpose(BBB)))
    end
  end

  M = Int[ ncols(g) for g in G]

  PT = Bool[ valuation(norm(quadratic_lattice(K, identity_matrix(K, nrows(G[i])), gram = G[i])), p) == S[i] for i in 1:length(S) ] # parity type I
  # could try with get_norm_valuation_from_gram_matrix(G[i], p)

  alpha = Int[]

  for i in 1:length(G)
    j = something(findfirst(v -> v[1] == S[i], V))
    v = V[j]
    if ncols(v[2]) != 0 && (!((S[i] - 1) in S) || !(PT[i-1])) && (!((S[i] + 1) in S) || !PT[i + 1])
      push!(alpha, i)
    end
  end

  beta = Int[]
  for i in 1:length(G)
    if !PT[i]
      continue
    end

    idx = findfirst(isequal(S[i] + 2), S)
    if idx === nothing || !PT[idx]
      push!(beta, i)
    end
  end

  rk = - sum(divexact(ncols(Q[2]) * (ncols(Q[2]) - 1), 2) for Q in V) + divexact(m * (m - 1), 2)
  @assert rk >= 0 # rk of maximal redundant quotient

  q = norm(p)
  res = 2^(length(alpha) + length(beta))
  N = count(PT) - length([i for i in 1:(length(S)-1) if PT[i] && PT[i + 1] && (S[i + 1] == S[i] + 1)]) + sum(Int[M[i] for i in 1:length(S) if !PT[i]])

  for i in 1:length(S)
    N += S[i] * divexact(M[i] * (M[i] + 1), 2)
    N += S[i] * M[i] * sum(Int[M[j] for j in (i + 1):length(S)])
  end

  for v in V
    mi = ncols(v[2])
    local QFT
    if mi  == 0
      continue
    elseif isodd(mi)
      QFT = "O"
    elseif mi > 0
      QFT = quadratic_form_type(v[2]) == 1 ? "O+" : "O-"
    end
    res *= QQFieldElem(group_order(QFT, mi, q))//2
  end

  beta = QQFieldElem(1, 2) * QQFieldElem(q)^N * res

  exp = QQFieldElem(m + 1, 2) * sum(S[i] * M[i] for i in 1:length(S)) # from det

  if isodd(m)
    exp += QQFieldElem(m + 1, 2)
    H = group_order("O", m, q)
  else
    exp += m
    d = discriminant(ambient_space(L))
    if is_local_square(d, p)
      H = group_order("O+", m, q)
    else
      Kt, t = polynomial_ring(K, "t", cached = false)
      E, = number_field(t^2 - denominator(d)^2 * d) # broken for non-integral polynomials
      v = valuation(discriminant(maximal_order(E)), p)
      if v == 0
        H = group_order("O-", m, q)
      else
        H = group_order("O", m - 1, q)
        exp += v * QQFieldElem(1 - m, 2)
      end
    end
  end

  @assert is_integral(exp)

  return QQFieldElem(q)^Int(ZZ(exp)) * H//2 * QQFieldElem(1)//beta
end

################################################################################
#
# Dyadic local densities after Cho, Lee and Lee (arXiv:2612.10202).
#
################################################################################

# The Gram matrix of pi^(-i) h on A_i, in Jordan coordinates (2.6).
# Compute the normalized order of O(B_i/Z_i) and whether its dimension is odd.
function _dyadic_quotient_factor(G, scales, i, pi, e, p, k, red, q)
  A = diagonal_matrix(eltype(G)[pi^(abs(i - scales[j])) * G[j] for j in eachindex(G)])
  n = nrows(A)
  vals = Union{Int, PosInf}[iszero(x) ? inf : valuation(x, p) for x in diagonal(A)]

  # Adapt the basis as in Lemma 6.1. Cancel leading terms of the same
  # parity until each remaining norm below 2 has a distinct parity.
  while true
    changed = false
    for j in 1:n
      vals[j] < e || continue
      for l in 1:n
        l == j && continue
        if vals[j] <= vals[l] < e && iseven(vals[l] - vals[j])
          power = pi^div(vals[l] - vals[j], 2)
          unit = divexact(A[l, l], A[j, j] * power^2)
          c = power * (red \ sqrt(red(unit)))
          add_row!(A, -c, j, l)
          add_column!(A, -c, j, l)
          new_val = iszero(A[l, l]) ? inf : valuation(A[l, l], p)
          @assert new_val > vals[l]
          vals[l] = new_val
          changed = true
        end
      end
    end
    changed || break
  end

  # Scale the adapted basis to a basis of B_i (6.7) and reduce h/(2 pi^i).
  powers = typeof(pi)[v < e ? pi^cld(e - v, 2) : one(pi) for v in vals]
  Q = zero_matrix(k, n, n)
  for j in 1:n
    Q[j, j] = red(divexact(powers[j]^2 * A[j, j], 2))
    for l in (j + 1):n
      Q[j, l] = red(powers[j] * powers[l] * A[j, l])
    end
  end

  R = kernel(Q + transpose(Q); side = :left)
  polar_rank = n - nrows(R)
  # Q on the polar radical is the square of a linear form. The quotient
  # retains one radical dimension exactly when this linear form is nonzero.
  odd = any(!iszero, diagonal(R * Q * transpose(R)))
  if odd
    return group_order("O", polar_rank + 1, q) / 2, true
  elseif iszero(polar_rank)
    return QQFieldElem(1), false
  end
  _, R = rref(R)
  C = _basis_complement(R)
  kind = quadratic_form_type(C * Q * transpose(C)) == 1 ? "O+" : "O-"
  return group_order(kind, polar_rank, q), false
end

# The Gram matrices are integral and have minimum scale 0.
function _dyadic_local_density(G, scales, p, pi)
  e = ramification_index(p)
  q = norm(p)
  ranks = Int[nrows(g) for g in G]
  n = sum(ranks)
  t = length(G)
  norm_generators = Vector{typeof(pi)}(undef, t)
  norms = Vector{Int}(undef, t)
  weights = Vector{Int}(undef, t)
  for j in 1:t
    norm_generators[j], norms[j], weights[j] =
      _dyadic_norm_weight(diagonal(G[j]), e + scales[j], p, pi)
  end
  defects = Matrix{Union{Int, PosInf}}(undef, t, t)
  for j in 1:t
    defects[j, j] = inf
    for l in 1:(j - 1)
      defect = relative_quadratic_defect(norm_generators[j] // norm_generators[l], p)
      defects[j, l] = defects[l, j] = defect
    end
  end

  # Theorem 6.7 uses the norm and weight of A_i at the occupied scales.
  # Lemma 7.1 also gives these exponents between the occupied scales.
  N = 0
  ranks_above = n
  previous_scale = 0
  previous_norm = 0
  previous_weight = 0
  previous_generator = 0
  components = 0
  factors = QQFieldElem(1)
  shifted_norms = zeros(Int, t)
  next_block = 1
  top = last(scales) + e
  k, reduction = residue_field(order(p), p)
  red = extend(reduction, base_ring(first(G)))
  unit_grams = eltype(G)[pi^(-scales[j]) * G[j] for j in 1:t]

  for i in 0:top
    for j in eachindex(G)
      shifted_norms[j] = norms[j] + 2 * max(0, i - scales[j])
    end
    norm_exp, generator = findmin(shifted_norms)
    weight_exp = minimum(min(weights[j] + 2 * max(0, i - scales[j]),
                             shifted_norms[j] + defects[j, generator])
                         for j in eachindex(G))

    # Each edge in the component graph removes one generator (7.7, 7.10).
    if 1 <= i < top
      val = e + i - 1
      components -= val >= weight_exp || (val >= norm_exp && iseven(val - norm_exp))
    end

    if next_block > t || i != scales[next_block]
      # Off the Jordan scales the polar form vanishes (Proposition 7.3).
      val = e + i
      components += val >= weight_exp || (val >= norm_exp && iseven(val - norm_exp))
      continue
    end

    # Equation (6.20), with f from (6.5) for each pair of successive scales.
    m = ranks[next_block]
    ranks_above -= m
    N += i * (div(m * (m + 1), 2) + m * ranks_above)
    N += e + (m - 1) * (fld(norm_exp + weight_exp, 2) - i)
    if next_block > 1
      norm_sum = previous_norm + norm_exp
      f = norm_sum - 2 * previous_scale
      if iseven(norm_sum)
        f = min(f + defects[previous_generator, generator],
                previous_norm + weight_exp - 2 * previous_scale,
                norm_exp + previous_weight - 2 * previous_scale,
                e + div(norm_sum, 2) - previous_scale)
      end
      N -= max(0, e - fld(f, 2))
    end
    previous_scale, previous_norm, previous_weight = i, norm_exp, weight_exp
    previous_generator = generator
    next_block += 1

    factor, odd = _dyadic_quotient_factor(unit_grams, scales, i, pi, e, p, k, red, q)
    factors *= factor
    components += odd
  end

  # Theorem 8.1. The factor of 2 for each even quotient is included in
  # group_order, and the factor for each odd quotient was divided by 2.
  return QQFieldElem(2)^(components - 1) * QQFieldElem(q)^N * factors
end

function _local_factor_dyadic(L::QuadLat, p)
  _, G, scales = jordan_decomposition(L, p)
  pi = elem_in_nf(uniformizer(p))
  if !iszero(first(scales))
    shift = first(scales)
    scaling = pi^(-shift)
    G = eltype(G)[scaling * g for g in G]
    scales = scales .- shift
  end
  density = _dyadic_local_density(G, scales, p, pi)

  # Convert density to the local mass factor using Kirschmer,
  # Definition 4.2.6 (also Remark 8.4 of Cho, Lee and Lee for even rank).
  n = rank(L)
  e = ramification_index(p)
  q = norm(p)
  det_val = sum(scales[j] * nrows(G[j]) for j in eachindex(G))
  twice_exp = (n + 1) * det_val
  if isodd(n)
    twice_exp += e * (n + 1)
    H = group_order("O", n, q)
  else
    twice_exp += 2 * n * e
    d = discriminant(rational_span(L))
    defect = relative_quadratic_defect(d, p)
    if defect isa PosInf
      H = group_order("O+", n, q)
    elseif defect == 2 * e
      H = group_order("O-", n, q)
    else
      # In the ramified case the discriminant exponent is 2e+1-d(d),
      # where the normalized defect is zero for odd valuation.
      twice_exp -= (n - 1) * (2 * e + 1 - defect)
      H = group_order("O", n - 1, q)
    end
  end
  return QQFieldElem(q)^divexact(twice_exp, 2) * H / (2 * density)
end

################################################################################
#
#  Local factor
#
################################################################################

# General local factor driver
function local_factor(L::QuadLat, p)
  # The local factor of L at the prime p in the Minkowski-Siegel mass formula
  @req order(p) == base_ring(L) "Ideal not an ideal of the base ring of the lattice"

  if rank(L) == 1
    return QQFieldElem(1)
  end

  if is_dyadic(p)
    if ramification_index(p) == 1
      return _local_factor_cho(L, p)
    end
    return _local_factor_dyadic(L, p)
  end

  # The odd primes
  _, G, s = jordan_decomposition(L, p)
  if length(s) == 1
    return QQFieldElem(1)
  end

  local f::QQFieldElem

  m = rank(L)
  q = norm(p)
  if isodd(m)
    f = QQFieldElem(group_order("O+", m, q))
  else
    d = discriminant(ambient_space(L))
    if isodd(valuation(d, p))
      f = QQFieldElem(group_order("O+", m - 1, q))
    elseif is_local_square(d, p)
      f = QQFieldElem(group_order("O+", m, q))
    else
      f = QQFieldElem(group_order("O-", m, q))
    end
  end

  N = QQFieldElem(0)

  for i in 1:length(s)
    mi = ncols(G[i])
    ri = sum(Int[ncols(G[j]) for j in (i + 1):length(s)])
    det = _discriminant(G[i])
    sq = is_local_square(det, p)[1]
    f = divexact(f, group_order(sq ? "O+" : "O-", mi, q))
    N = N - s[i] * divexact(mi*(mi+1), 2) - s[i] * mi * ri
    N = N + s[i] * mi * (m + 1)* 1//2 # volume?
  end

  if iseven(m) && isodd(valuation(d, p))
    N = N + QQFieldElem(1 - m, 2)
  end

  @assert is_integral(N)

  return q^Int(ZZ(N)) * f
end

################################################################################
#
#  Mass of a quadratic lattice
#
################################################################################

function mass(L::QuadLat)
  fl, m = _exact_standard_mass(L)

  if fl
    return abs(m) * local_mass(L)
  end

  lm = local_mass(L)

  prec = 10
  mu = _minkowski_multiple(nf(base_ring(L)), rank(L))

  d = mu * numerator(lm)

  while true
    z = d * _standard_mass(L, prec)
    fl, b = unique_integer(z)
    if fl
      return abs(b)//d * lm
    end
    prec += 2
  end
end

function _exact_standard_mass(L::QuadLat)
  m = rank(L)
  if m == 0
    return true, QQFieldElem(1)
  elseif m == 1
    return true, QQFieldElem(1, 2)
  end

  R = base_ring(L)
  K = nf(R)
  r = div(m, 2)

  fl = true

  standard_mass = QQ(2)^(-absolute_degree(K) * r)
  if isodd(m)
    #standard_mass *= prod(dedekind_zeta_exact(K, -i) for i in 1:2:(m-2))
    if _exact_dedekind_zeta_cheap(K)
      standard_mass *= prod(QQFieldElem[dedekind_zeta_exact(K, -i) for i in 1:2:(m-2)])
    else
      return false, QQFieldElem(0)
    end
  else
    #standard_mass *= prod(dedekind_zeta_exact(K, -i) for i in 1:2:(m-3))

    if _exact_dedekind_zeta_cheap(K)
      standard_mass *= prod(QQFieldElem[dedekind_zeta_exact(K, -i) for i in 1:2:(m-3)])
    else
      return false, QQFieldElem(0)
    end

    dis = discriminant(rational_span(L))
    if is_square(dis)[1]
      if _exact_dedekind_zeta_cheap(K)
        standard_mass *= dedekind_zeta_exact(K, 1 - r)
      else
        return false, QQFieldElem(0)
      end
    else
      Kt, t = polynomial_ring(K, "t", cached = false)
      E, = number_field(t^2 - denominator(dis)^2 * dis, "b", cached = false)
      if _exact_L_function_cheap(E)
        standard_mass *= _exact_L_function(E, 1 - r)
      else
        return false, QQFieldElem(0)
      end
    end
  end

  return true, abs(standard_mass)
end

function local_mass(L::QuadLat)
  lf = QQFieldElem(1)
  if rank(L) <= 1
    # all local factors are 1; the mass 1//2 in rank 1 is the standard mass
    return lf
  end

  for p in bad_primes(L, even = true)
    lf *= local_factor(L, p)
  end

  return lf
end

# The logic is not quite correct, because the precision is only ever increased in the quadratic case ...
function _standard_mass(L::QuadLat, prec::Int = 10)
  m = rank(L)
  RR = ArbField(64)
  if m == 0
    return RR(QQFieldElem(1))
  elseif m == 1
    return RR(QQFieldElem(1, 2))
  end

  R = base_ring(L)
  K = nf(R)
  r = div(m, 2)

  __standard_mass = QQ(2)^(-absolute_degree(K) * r)
  if isodd(m)
    standard_mass = __standard_mass * prod(dedekind_zeta(K, -i, prec) for i in 1:2:(m-2))
  else
    standard_mass = __standard_mass * reduce(*, (dedekind_zeta(K, -i, prec) for i in 1:2:(m-3)), init = one(QQFieldElem))

    dis = discriminant(rational_span(L))
    if is_square(dis)[1]
      #standard_mass *= dedekind_zeta_exact(K, 2 - r)
      standard_mass *= dedekind_zeta(K, 1 - r, prec)
    else
      Kt, t = polynomial_ring(K, "t", cached = false)
      E, = number_field(t^2 - denominator(dis)^2 * dis, "b", cached = false)
      wprec = prec
      local relzeta
      while true
        relzeta = _L_function(E, 1 - r, wprec)
        if radiuslttwopower(relzeta, -prec)
          break
        end
        wprec = wprec + 1
      end
      standard_mass *= relzeta
      #standard_mass *= dedekind_zeta_exact(Eabs, 1 - r, prec, true)
    end
  end

  mass = abs(standard_mass)
end

function mass(L::QuadLat, prec)
  return _standard_mass(L, prec) * local_mass(L)
end

################################################################################
#
#  Exact values of Dedekind zeta values
#
################################################################################

# To probe if we can compute the L-function of the relative extension E cheaply.
function _exact_L_function_cheap(E)
  K = base_field(E)

  if !is_totally_real(K)
    return false
  end

  if !is_totally_real(E)
    return false
  end

  return true
end

# L-function of a relative quadratic extension E at the negative integer s
function _L_function(E, s, prec)
  if s <= 0
    return _L_function_negative(E, s, prec)
  else
    return _L_function_positive(E, s, prec)
  end
end

function _L_function_negative(E, s, prec)
  K = base_field(E)
  Eabs = absolute_simple_field(E)[1]
  @assert is_totally_complex(Eabs)

  # I want to reflect to 1 - s
  sp = 1 - s
  d = abs(divexact(discriminant(maximal_order(Eabs)), discriminant(maximal_order(K))))
  @assert isodd(sp)

  n = degree(K)

  wprec = 8 * prec
  R = ArbField(wprec, cached = false)

  local pref::ArbFieldElem

  while true
    R = ArbField(wprec, cached = false)
    pref = inv((2 * const_pi(R)))^sp * (-1)^div(sp - 1, 2) * 2  * factorial(ZZRingElem(sp - 1))
    pref = pref^n
    pref = pref * R(d)^(sp - 1//2)
    if radiuslttwopower(pref, -64)
      break
    end
    wprec = 2 * wprec
  end

  i = 0

  while true
    i += 1
    z = _L_function_positive(E, sp, prec + i)
    res = z * pref
    if radiuslttwopower(res, -prec)
      return res
    end
  end
end

function _L_function_positive(E, s, prec)
  K = base_field(E)
  if s == 1
    return _L_function_at_1(E, prec)
  end
  Eabs = absolute_simple_field(E)[1]
  Eabs, = simplify(Eabs)
  @assert is_totally_complex(E)
  @assert s > 1

  R = ArbField(4 * prec, cached = false)

  i = 0
  while true
    i += 1

    z = dedekind_zeta(Eabs, s, prec + i)//dedekind_zeta(K, s, prec + (i + 2))
    if radiuslttwopower(z, -prec)
      return z
    end
  end
end

function _L_function_at_1(E, prec)
  K = base_field(E)
  Eabs, EabsToE = absolute_simple_field(E)
  @assert is_totally_complex(E)
  Eabs, simp = simplify(Eabs, cached = false)
  d = divexact(discriminant(maximal_order(Eabs)),
               discriminant(maximal_order(K)))

  d = abs(d)

  n = degree(K)
  CLE, = class_group(maximal_order(Eabs))
  hE = order(CLE)
  CLK, = class_group(K)
  hK = order(CLK)
  UE, mUE = unit_group(maximal_order(Eabs))
  UK, mUK = unit_group(maximal_order(K))

  TE, mTE = torsion_unit_group(Eabs)

  mu = order(TE)

  gens_for_subgroup = elem_type(UE)[]
  for i in 1:ngens(UK)
    u = mUK(UK[i])
    uu = E(elem_in_nf(u))
    uuu = simp\(EabsToE\uu)
    push!(gens_for_subgroup, mUE\uuu)
  end
  push!(gens_for_subgroup, mUE\mTE(TE[1]))
  S, mS = quo(UE, gens_for_subgroup)
  @assert order(S) <= 2
  Q = order(S)

  wprec = 2 * prec
  while true
    RR = ArbField(wprec, cached = false)
    val = hE//hK * (2 * const_pi(RR))^n // (Q * order(TE) * sqrt(RR(d)))
    if radiuslttwopower(val, prec)
      return val
    end
    wprec = 2 * wprec
  end
end

# This is an exact version, but I don't think.
function _exact_L_function(E, s)
  if absolute_degree(E) == 2
    k = 1 - s
    Eabs = absolute_simple_field(E)[1]
    if is_totally_real(Eabs)
      d = discriminant(maximal_order(Eabs))
      return _bernoulli_kronecker(k, d)//-k
    end
  end

  Eabs = absolute_simple_field(E)[1]
  K = base_field(E)
  return dedekind_zeta_exact(Eabs, s)//dedekind_zeta_exact(K, s)
end

# Probe if the exact computation of the Dedekind zeta function is cheap
function _exact_dedekind_zeta_cheap(K)
  return is_totally_real(K)
end

################################################################################
#
#  Dedekind zeta function evaluation a la Attwell-Duval
#
################################################################################

# This works :)
#
# But it is really slow for s = -1 (s = 2), since the Euler product
# converges only "linear", that is doubling the number of primes only doubles
# the precision.

function _truncated_euler_product(K::AbsSimpleNumField, T::Int, s, RR::ArbField)
  z = one(RR)
  OK = maximal_order(K)
  p = 2
  #@show s, T
  while p <= T
    dectyp = prime_decomposition_type(OK, p)
    for (f, e) in dectyp
      z = z * inv(1 - RR(ZZRingElem(p)^f)^(-s))
    end
    p = next_prime(p)
  end

  return z
end

function _local_correction(K, p, RR)
  lp = prime_decomposition_type(maximal_order(K), p)
  z = one(RR)
  for (f, e) in lp
    z = z * inv((RR(1) - inv(RR(p)^(2 * f))))
  end

  z = z * (RR(1) - inv(RR(p)^2))^degree(K)
  return z
end

function _dedekind_zeta_attwell_duval_positive(K::AbsSimpleNumField, s, prec::Int)
  RR = ArbField(512)
  d = degree(K)
  #@show prec

  local_cor = prod(ArbFieldElem[_local_correction(K, p, RR) for p in primes_up_to(100)])
  #@show local_cor

  _b = RR(s - 1) * (root(RR(2)^(-prec + 1)//(local_cor * zeta(RR(s))^d) + 1, d) - 1)

  #@show _b

  #@show inv(_b)

  _T = upper_bound(ZZRingElem, root(inv(_b), s - 1))

  _Tint = Int(_T)

  b = local_cor * zeta(RR(s))^d * (RR(d) + 1)//(RR(s - 1))//(RR(2))^(-(prec + 1))
  bb = root(b, s - 1)
  T = upper_bound(ZZRingElem, bb)
  # z_K(s) - truncated at T < 1/2^(prec + 1)
  @assert fits(Int, T)
  Tint = Int(T)

  @assert local_cor * zeta(RR(s))^d * ((1 +1//((s - 1) * RR(Tint)^(s - 1)))^d - 1) < (RR(2))^(-(prec + 1))

#  otherbound = local_cor * zeta(RR(s))^d * ((1 +1//((s - 1) * RR(div(Tint, 2))^(s - 1)))^d - 1)
#
#  while otherbound < RR(2)^(-prec - 1)
#    Tint = div(Tint, 2)
#    otherbound = local_cor * zeta(RR(s))^d * ((1 + 1//((s - 1) * RR(div(Tint, 2))^(s - 1)))^d - 1)
#  end
#
#  otherbound = zeta(RR(s))^d * ((1 + 1//((s - 1) * RR(Tint)^(s - 1)))^d - 1)
#  @assert radiuslttwopower(otherbound, -prec - 1)
#

  wprec = 3 * prec

  error_arf = arf_struct(0, 0, 0, 0)
  ccall((:arf_set_si_2exp_si, libflint), Nothing,
        (Ref{arf_struct}, Int, Int), error_arf, Int(1), Int(-(prec + 1)))

  local valaddederror

  while true
    RR = ArbField(wprec)
    z = _truncated_euler_product(K, Tint, s, RR)

    wprec = 2 * wprec

    valaddederror = deepcopy(z)
    ccall((:arb_add_error_arf, libflint), Nothing,
                (Ref{ArbFieldElem}, Ref{arf_struct}), valaddederror, error_arf)

    if radiuslttwopower(valaddederror, -prec)
      break
    end
  end

  Nemo._arf_clear_fn(error_arf)

  return valaddederror
end

function _dedekind_zeta_attwell_duval_negative(K::AbsSimpleNumField, s, target_prec::Int)
  @assert s < 0
  if iseven(s)
    return zero(ArbField(target_prec))
  end
  sp = 1 - s
  z = _dedekind_zeta_attwell_duval_positive(K, sp, target_prec + 1)
  zprec = precision(parent(z))
  wprec = zprec * 2
  RR = ArbField(wprec)
  dK = abs(discriminant(maximal_order(K)))
  d = degree(K)

  local res

  i = 1

  local prefac

  _wprec = 64
  while true
    RR = ArbField(_wprec)
    CK = RR(dK)//(const_pi(RR)^d * 2^d)
    prefac = (-1)^(div(d * sp, 2)) * CK^sp * (2 * RR(factorial(ZZRingElem(sp) - 1)))^d//sqrt(RR(dK))
    if radiuslttwopower(prefac, -4 * target_prec)
      break
    end
    _wprec = 2 * _wprec
  end

  _target_prec = target_prec

  while true
    res = prefac * z

    res_old = res
    if radiuslttwopower(res, -target_prec)
      break
    end
    _target_prec = Int(ceil(1.1 * _target_prec))
    z = _dedekind_zeta_attwell_duval_positive(K, sp, _target_prec)
    #@show radiuslttwopower(z, -_target_prec)
  end
  return res
end

function dedekind_zeta(K::AbsSimpleNumField, s::Int, prec::Int)
  @req s != 0 && s != 1 "Point $s is a pole"
  r1, r2 = signature(K)
  if r2 == 0
    if s > 0
      return _dedekind_zeta_attwell_duval_positive(K, s, prec)
    else
      return _dedekind_zeta_attwell_duval_negative(K, s, prec)
    end
  else
    if s < 0
      return zero(ArbField(prec))
    else
      return _dedekind_zeta_attwell_duval_positive(K, s, prec)
    end
  end
end

################################################################################
#
#  Group orders of classical linear groups groups
#
################################################################################

# Some group orders for classical linear groups G_m(q), where
# G is "O+", "O-", "G", "U", or "Sp"
function group_order(G::String, m::Int, q::ZZRingElem)
  if G[1] != 'O'
    if G[1] == 'G' # GL_m
      o = prod(QQFieldElem[ 1 - QQFieldElem(q)^(-j) for j in 1:m ])
    elseif G[1] == 'U' # U_m
      o = prod(QQFieldElem[ 1 - QQFieldElem(-q)^(-j) for j in 1:m ])
    else # Default Sp_m
      o = prod(QQFieldElem[ 1 - QQFieldElem(q)^(-j) for j in 2:2:m ])
    end
  else # orthogonal case
    if iseven(m)
      k = div(m, 2)
      e = G[2] == '+' ? 1 : -1
      o = 2 * (1 - e * QQFieldElem(q)^(-k)) * prod(QQFieldElem[ 1 - QQFieldElem(q)^(-j) for j in 2:2:(m-2)])
    else
      o = 2 * prod(QQFieldElem[1 - QQFieldElem(q)^(-j) for j in 2:2:m])
    end
  end
  return o
end

# Determines type of an orthgonal group over a finite field of even
# characteristic.
function quadratic_form_type(v)
  return _orthogonal_signum_even(v + transpose(v), v)
end

# Bring symmetric form into standard form
function _orthogonal_signum_even(form, quad)
	basis = form^0
	skip = Int[]
	for i in 1:(nrows(form)-1)
    # find first non-zero entry in i-th row
    d = 1
    while d in skip || iszero(form[i, d])
      d = d + 1
    end
    push!(skip, d)
    # clear entries in row and column
    for j in (d + 1):nrows(form)
      c = divexact(form[i, j], form[i, d])
      if !iszero(c)
        for k in 1:nrows(form)
          form[k, j] = form[k, j] - c * form[k, d]
        end

        for k in 1:ncols(form)
          form[j, k] = form[j, k] - c * form[d, k]
        end

        for k in 1:ncols(form)
          basis[j, k] = basis[j, k] - c * basis[d, k]
        end
      end
    end
  end
  # reshuffle basis
  c = typeof(basis)[]
  j = Int[]
  for i in 1:nrows(form)
    if !(i in j)
      k = form[i, skip[i]]
      push!(c, inv(k) * sub(basis, i:i, 1:ncols(basis)))
      push!(c, sub(basis, skip[i]:skip[i], 1:ncols(basis)))
      push!(j, skip[i])
    end
  end

  basis = c
  Rt, t = polynomial_ring(base_ring(form), "t", cached = false)
  sgn = 1
  for i in 1:2:(nrows(form) - 1)
    c = (basis[i] * quad * transpose(basis[i]))[1, 1]
    if iszero(c)
      continue
    else
      j = (basis[i + 1] * quad * transpose(basis[i + 1]))[1, 1]
      if iszero(j)
        continue
      else
        pol = t^2 + inv(j) * t + inv(j) * c
        if !is_irreducible(pol)
          continue
        else
          sgn = -sgn
        end
      end
    end
  end
  return sgn
end

# A multiple of orders is given by Serre in:
# Bounds for the orders of the finite subgroups of G(k)
# It is also in Feit:
# Finite linear groups and .. Minkowski ... Schur
#
# See also http://oeis.org/A053657

# https://mathoverflow.net/questions/15127/the-maximum-order-of-finite-subgroups-in-gln-q?noredirect=1&lq=1
#
# https://mathoverflow.net/questions/168292/maximal-order-of-finite-subgroups-of-gln-z?noredirect=1&lq=1
#In fact, I have a copy of a preprint by Feit of this paper. I have not checked the results, but here is what Feit says: the group of signed permutation matrices is of maximal order as a finite subgroup of GL(𝑛,ℚ), except in the following cases (Feit's Theorem A).
#
#𝑛=2,𝑊(𝐺2) of order 12.
#
#𝑛=4,𝑊(𝐹4), order 1152.
#
#𝑛=6,𝑊(𝐸6)×𝐶2, order 103680.
#𝑛=7,𝑊(𝐸7), order 2903040.
#𝑛=8,𝑊(𝐸8), order 696729600.
#
#𝑛=9,𝑊(𝐸8)×𝑊(𝐴1), order 1393459200 (reducible).
#
#𝑛=10,𝑊(𝐸8)×𝑊(𝐺2), order 8360755200 (reducible).


function _minkowski_multiple(n)
  if n == 1
    return ZZRingElem(2)
  elseif n == 2
    return ZZRingElem(24)
  elseif n == 3
    return ZZRingElem(48)
  else
    bernoulli_cache(n)
    if isodd(n)
      return 2 * _minkowski_multiple(n - 1)
    else
      return denominator(divexact(bernoulli(n), n)) * _minkowski_multiple(n - 1)
    end
  end
end

################################################################################
#
#  Minkowski/Schur constants for number fields
#
################################################################################

# Computes an integer B, such that for any finite subgroup G of GL_n(K) the order
# of G divides B.
#
# Reference:
# Robret M. Guralnick and Martin Lorenz, "Orders of Finite Groups of Matrices"
#
# The idea is that the p' part of divides the p' part of GL_n(O/P), where P is
# any prime above p. Use primes until the bound does not change.
#
# This is in general not sharp, since it uses a heuristic. There is actually
# a "closed" formula for this number (see loc. cit.), but it requires a lot of
# expensive computations.
function _minkowski_multiple(K, n)
  OK = maximal_order(K)
  p = 2
  dec = prime_decomposition_type(OK, p)
  f2 = minimum(Int[f for (f, e) in dec])
  p = 3
  dec = prime_decomposition_type(OK, p)
  f3 = minimum(Int[f for (f, e) in dec])
  q2 = ZZRingElem(2)^f2
  q3 = ZZRingElem(3)^f3
  glf2 = prod(ZZRingElem[q2^i - 1 for i in 1:n])
  glf3 = prod(ZZRingElem[q3^i - 1 for i in 1:n])
  twopart, = ppio(glf3, ZZRingElem(2))
  cand = glf2 * twopart
  stab = 0
  while true
    dec = prime_decomposition_type(OK, p)
    ppart, = ppio(cand, ZZRingElem(p))
    f = minimum(Int[f for (f, e) in dec])
    q = ZZRingElem(p)^f
    glf = prod(ZZRingElem[q^i - 1 for i in 1:n])
    old_can = cand
    cand = gcd(cand, glf * ppart)
    if old_can == cand
      stab += 1
    end
    if stab > 20
      return cand
    end
    p = next_prime(p)
  end
  return cand
end

# Also allow QQ, to allow for more uniform code calling _minkowski_multiple
_minkowski_multiple(K::QQField, n) = _minkowski_multiple(n)


################################################################################
#
#  Denominator bounds for Dedekind zeta function values
#
################################################################################

# See Andreatta, Goren: "Hilbert Modular Forms: mod p and p-Adic Aspects"
# K must be totally real
function _denominator_valuation_bound(K, ss, p)
  s = 1 - ss
  @assert s > 0 && iseven(s)

  l(n) = n <= 2 ? n - 1 : n - 2
  if p == 2
    t = prime_decomposition_type(maximal_order(K), Int(p))
    rm = Tuple{Int, ZZRingElem}[ remove(e, p) for (f, e) in t ]
    ew = minimum(Int[p^e for (e, _) in rm ])
    et = minimum(Int[m for (_, m) in rm ])
    n = 0
    ewval = valuation(ew, p)
    sval = valuation(s, 2)
    while sval + ewval >= l(n)
      n += 1
    end
    return max(0, n - 1 - degree(K))
  elseif is_ramified(maximal_order(K), p)
    _lp = prime_decomposition(maximal_order(K), Int(p))
    t = prime_decomposition_type(maximal_order(K), Int(p))
    rm = Tuple{Int, ZZRingElem}[ remove(e, p) for (f, e) in t ]
    ew = minimum(Int[p^e for (e, _) in rm ])
    et = minimum(Int[m for (_, m) in rm ])
    return valuation(s, p) + 1 + valuation(ew, p)
  elseif mod(s, p - 1) == 0
    ss = divexact(s, p - 1)
    return valuation(ss, p) + 1
  else
    return 0
  end
end

function _denominator_bound(K, ss)
  s = 1 - ss
  @assert s > 0 && iseven(s)

  d = one(ZZRingElem)

  OK = maximal_order(K)

  d = d * ZZRingElem(2)^_denominator_valuation_bound(K, ss, 2)

  for p in ramified_primes(maximal_order(K))
    d = d * ZZRingElem(p)^_denominator_valuation_bound(K, ss, p)
  end

  for p in primes_up_to(s + 1)
    if is_ramified(OK, p) || p == 2
      continue
    end
    if mod(s, p - 1) == 0
      d = d * ZZRingElem(p)^_denominator_valuation_bound(K, ss, p)
    end
  end
  return d
end

################################################################################
#
#  Functionality for the totally real quadratic case
#
################################################################################

function _modulus_of_kronecker_as_dirichlet(D)
  return abs(fundamental_discriminant(D))
end

function _bernoulli_kronecker(z::IntegerUnion, D)
  return _bernoulli_kronecker(Int(z), D)
end

function _bernoulli_kronecker(z::Int, D)
  @assert z >= 0
  D1 = fundamental_discriminant(D)
  f = abs(D1)
  K = QQ
  Rt, t = power_series_ring(K, z + 3, "t", cached = false, model = :capped_absolute)
  denom = exp(f*t) - 1
  #@show [_kronecker_as_dirichlet(a, N) for a in 1:Int(f)]
  num = sum(elem_type(Rt)[_kronecker_symbol(D1, a) * t * exp(a * t) for a in 1:Int(f)])
  F = divexact(num, denom)
  p = precision(F)
  @assert p >= z + 1
  return coeff(F, z) * factorial(ZZRingElem(z))
end

function _kronecker_as_dirichlet(n, D)
  if gcd(n, D) == 1
    return _kronecker_symbol(_modulus_of_kronecker_as_dirichlet(D), n)
  end
  return 0
end

function _kronecker_symbol(n, m)
  res = 1
  # deal with zero denominator
  if m == 0
    if abs(n) == 1
      return 1
    else
      return 0
    end
  end
  # deal with negative denom
  if m < 0
    if n < 0
      res*= -1
    end
    m = -m
  end
  # deal with even denominator
  e, m = remove(m, 2)
  if e > 0 && iseven(n)
    return 0
  end
  if isodd(e)
    nmod8 = mod(n, 8)
    if nmod8 == 3 || nmod8 == 5
      res *= -1
    end
  end
  if m == 1
    return res
  end
  res *= _jacobi_symbol(n, m)
  return res
end

# don't use this, this is slow
function _jacobi_symbol(n, m)
  @req m >= 3 "Second argument $(m) must be >= 3"
  @assert isodd(m)
  if !isone(gcd(n, m))
    return 0
  end

  res = 1
  for (p, e) in factor(m)
    if isodd(e)
      res *= jacobi_symbol(n, p)
    end
  end
  return res
end


################################################################################
#
#  Dedekind zeta exact for totally real
#
################################################################################

function dedekind_zeta_exact(K::AbsSimpleNumField, s::Int)
  @assert is_totally_real(K)
  @assert s < 0

  if iseven(s)
    return zero(QQFieldElem)
  end

  if isodd(s)
    k = 1 - s
    if absolute_degree(K) == 1
      return bernoulli(k)//-k
    elseif absolute_degree(K) == 2
      Kabs = absolute_simple_field(K)[1]
      if is_totally_real(K)
        d = discriminant(maximal_order(Kabs))
        return bernoulli(k) * _bernoulli_kronecker(k, d)//k^2
      end
    end
  end

  d = _denominator_bound(K, s)
  n = Int(nbits(d)) - 1

  while true
    ded = dedekind_zeta(K, s, n)
    z  = d * ded
    fl, b = unique_integer(z)
    if fl
      return b//d
    end
    n += 1
  end
end
