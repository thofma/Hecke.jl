################################################################################
#
#  Integer-only Fincke-Pohst enumeration (finckepohstint)
#
#  Inspired by https://github.com/olitb/lattools from Chenevier and Taibi
#
#  - For a positive definite integral Gram matrix G, the preprocessing computes
#    a permuted triangular decomposition and clears its denominators.
#  - Fincke-Pohst then enumerates in a bounded ellipsoid using integer
#    arithmetic only.
#  - There are batch and iterator versions
#  - both use Int when all intermediate values provably fit and otherwise fall
#    back to ZZRingElem.
#  - Enumerate only up to sign
#  - The code also does CVP:
#      - Given a (rational) target vector t, find all x with
#                         (x - t) * G * (x - t)^t <= M
#      - CVP "mode" is distinguished using a type parameter on the context
#        object
#     - in the preprocessing, each recursive center is shifted by the
#       corresponding triangular coordinate of t. If D clears the denominators of
#       t, the preprocessing scales squared distances and the level
#       denominators by D^2, and the denominators by D.
#     - CVP mode does not apply the short-vector sign symmetry
#       and includes the zero vector if appropriate
#
################################################################################

struct FinckePohstInt end

# Permuted Gaussian reduction with denominators.
#
# Like a Cholesky decomposition, but at each step we pick the basis vector
# with smallest diagonal entry, and we track lcm of denominators at each
# level of the recursion.
#
# Returns (per, R, c) where:
#   per: permutation (1-indexed)
#   R: Vector of (diagonal_entry, off_diagonal_coefficients)
#   c: Vector of lcm denominators, length n+1, with c[n+1] = 1
#
# The elimination is fraction free (Bareiss): after the pivots i_1, ..., i_k
# the matrix which is left is B / p, where B is integral and p is the last
# pivot B[i_k, i_k], and 1 at the start. Eliminating the pivot i gives
#
#   B'[a, b] = (B[a, b] * B[i, i] - B[a, i] * B[i, b]) / p,
#
# which is integral. So the diagonal entry of the level is B[i, i] / p, the
# coefficients are B[i, a] / B[i, i], and the lcm of the denominators of
# the entries of B / p is p / gcd(p, all entries of B). Only the lower
# triangle of B is used.
function _cholesky_integral_denom(gram::ZZMatrix)
  n = nrows(gram)
  B = Matrix{ZZRingElem}(gram)
  active = collect(1:n)
  per = Int[]
  R = Tuple{QQFieldElem, Vector{QQFieldElem}}[]
  rows = Vector{ZZRingElem}[]
  c = QQFieldElem[]
  p = one(ZZ)
  for k in 1:n
    # Find index with smallest diagonal
    mi = active[1]
    for i in active
      if B[i, i] < B[mi, mi]
        mi = i
      end
    end
    g = p
    for (s, a) in enumerate(active)
      isone(g) && break
      for t in 1:s
        g = gcd(g, B[a, active[t]])
      end
    end
    push!(c, QQ(divexact(p, g)))
    piv = B[mi, mi]
    # the row of the pivot; only the entries of the indices which are left
    # are needed
    row = Vector{ZZRingElem}(undef, n)
    for i in active
      row[i] = deepcopy(mi >= i ? B[mi, i] : B[i, mi])
    end
    filter!(!=(mi), active)
    for (s, a) in enumerate(active), t in 1:s
      z = B[a, active[t]]
      mul!(z, z, piv)
      submul!(z, row[a], row[active[t]])
      divexact!(z, z, p)
    end
    push!(per, mi)
    push!(R, (piv // p, QQFieldElem[]))
    push!(rows, row)
    p = piv
  end
  for k in 1:n, j in (k + 1):n
    push!(R[k][2], rows[k][per[j]] // rows[k][per[k]])
  end
  push!(c, QQ(1))
  return per, R, c
end

mutable struct CholeskyIntegralDenom
  gram::ZZMatrix
  per::Vector{Int}
  R::Vector{Tuple{QQFieldElem, Vector{QQFieldElem}}}
  c::Vector{QQFieldElem}
end

CholeskyIntegralDenom(G::ZZMatrix) =
  CholeskyIntegralDenom(G, _cholesky_integral_denom(G)...)

# Context for integer-only enumeration
mutable struct FinckePohstIntCtx{T, CVP}
  M::T                  # upper bound
  n::Int                  # dimension
  e::Vector{Vector{T}}  # off-diagonal (integer)
  b::Vector{T}          # denominators
  shift::Vector{T}      # scaled target coordinates (zero for SVP)
  doc::Vector{T}        # d[i]/c[i]
  docp1::Vector{T}      # d[i]/c[i+1]
  mu::Vector{T}         # scaled diagonal
  lambda::Vector{T}     # c[i] * R[i][1]
  tlob::Vector{T}       # 2 * lambda[i] / b[i]
  x::Vector{T}          # current vector
end

function _finckepohst_target_denominator(target::Vector{QQFieldElem})
  D = one(ZZ)
  for x in target
    D = lcm!(D, D, denominator(x))
  end
  return D
end

# Preprocess gram matrix for integer-only enumeration.
# gram must be a positive definite integral matrix, M the upper bound.
# If dolll is true, applies LLL first.
# Returns (ok, ctx, per_or_U) where ok is true if preprocessing succeeded.
# If overflow occurs during the _ub check, returns false and no ctx.
# per_or_U is either a permutation (Vector{Int}) or a ZZMatrix transform.
function _try_prepare_finckepohstint_small(gram::ZZMatrix, M::Int,
                                           chol = CholeskyIntegralDenom(gram);
                                           target::Union{Nothing, Vector{QQFieldElem}} = nothing)
  n = nrows(gram)
  @assert n > 0
  @assert M >= 0
  @assert target === nothing || length(target) == n

  per = chol.per
  R = chol.R
  c = chol.c
  is_cvp = target !== nothing
  # Clearing the target denominator D scales squared distances by D^2.
  # Scaling every c[i] by D^2 and every b[i] by D keeps the recurrence
  # integer-only; in particular, mu is unchanged.
  D_large = is_cvp ? _finckepohst_target_denominator(target) : one(ZZ)
  D2_large = D_large^2

  # Convert c to integers (they are lcm of denominators, hence integers)
  c_int = Vector{Int}(undef, n + 1)
  c_int_large = Vector{ZZRingElem}(undef, n + 1) # we need to compute lcms later of the c_int elements and check for overflow
  for i in 1:n+1
    nc = numerator(c[i]) * D2_large
    if !fits(Int, nc)
      return false, nothing, nothing
    else
      c_int_large[i] = nc
      c_int[i] = Int(nc)
    end
  end

  # Compute derived integer arrays
  d = Vector{Int}(undef, n)
  b = Vector{Int}(undef, n)
  mu = Vector{Int}(undef, n)
  e_arr = Vector{Vector{Int}}(undef, n)
  shift = zeros(Int, n)
  lambda = Vector{Int}(undef, n)
  tlob = Vector{Int}(undef, n)
  doc = Vector{Int}(undef, n)
  docp1 = Vector{Int}(undef, n)

  for i in 1:n
    l = lcm(c_int_large[i], c_int_large[i + 1])
    if !fits(Int, l)
      return false, nothing, nothing
    else
      d[i] = Int(l)
    end
  end

  for i in 1:n
    # b[i] = lcm of denominators of R[i][2]
    if isempty(R[i][2])
      if !fits(Int, D_large)
        return false, nothing, nothing
      end
      b[i] = Int(D_large)
    else
      bi = D_large * reduce(lcm, (denominator(q) for q in R[i][2]))
      if !fits(Int, bi)
        return false, nothing, nothing
      end
      b[i] = Int(bi)
    end
  end

  for i in 1:n
    # mu[i] = d[i] * R[i][1] / b[i]^2
    mu_val = d[i] * (R[i][1] // b[i]) // b[i]
    @assert is_integer(mu_val)
    if !fits(Int, numerator(mu_val))
      return false, nothing, nothing
    end
    mu[i] = Int(numerator(mu_val))

    # e[i] = vector of b[i] * R[i][2][j] for j in 1:n-i
    e_arr[i] = Vector{Int}(undef, length(R[i][2]))
    for j in 1:length(R[i][2])
      eij = numerator(b[i] * R[i][2][j])
      if !fits(Int, eij)
        return false, nothing, nothing
      end
      e_arr[i][j] = Int(eij)
    end

    if is_cvp
      tau = target[per[i]]
      for j in (i + 1):n
        tau += R[i][2][j - i] * target[per[j]]
      end
      si = numerator(b[i] * tau)
      @assert is_integer(b[i] * tau)
      if !fits(Int, si)
        return false, nothing, nothing
      end
      shift[i] = Int(si)
    end

    # lambda[i] = c[i] * R[i][1]
    lambda_val = c_int[i] * R[i][1]
    @assert is_integer(lambda_val)
    if !fits(Int, numerator(lambda_val))
      return false, nothing, nothing
    end
    lambda[i] = Int(numerator(lambda_val))

    # tlob[i] = 2 * lambda[i] / b[i]; 2 * lambda[i] need not fit in Int
    tlob_val, rem = divrem(2 * ZZ(lambda[i]), b[i])
    @assert is_zero(rem)
    if !fits(Int, tlob_val)
      return false, nothing, nothing
    end
    tlob[i] = Int(tlob_val)

    # doc[i] = d[i] / c[i]
    doc[i] = divexact(d[i], c_int[i])

    # docp1[i] = d[i] / c[i+1]
    docp1[i] = divexact(d[i], c_int[i + 1])
  end

  # Overflow check: compute an upper bound on all intermediate values
  # in _finckepohstint_rec! and verify that they fit in Int.
  # This follows the approach of Chenevier-Taibi (prepare_finckepohstint in lattools).
  _ub = max(ZZ(M) * ZZ(maximum(d)), 2 * ZZ(maximum(lambda)))
  _ub = max(_ub, ZZ(maximum(b)))
  _ub = max(_ub, ZZ(maximum(tlob)))
  _ub = max(_ub, ZZ(maximum(mu)))

  if n > 1
    for i in 1:n - 1
      if !isempty(e_arr[i])
        _ub = max(_ub, maximum(x -> abs(ZZ(x)), e_arr[i]))
      end
    end
  end
  for i in 1:n
    _ub = max(_ub, ZZ(mu[i]) * ZZ(b[i] - 1)^2)
  end
  for i in 1:n
    _ub = max(_ub, isqrt(4 * ZZ(lambda[i]) * ZZ(c_int[i]) * ZZ(M)) + ZZ(lambda[i]))
  end

  # Absolute values are taken in ZZ or as unsigned integers: for the smallest
  # machine integer the absolute value as a machine integer is negative, and
  # read as an unsigned integer it is the right value.
  #
  # The part of the bound which depends on upper bounds `_ubx` for the
  # absolute values of the coordinates x[i] of the vectors which are
  # enumerated, where x[i] is the coordinate with index per[i].
  _ub_other = _ub
  function _ub_with(_ubx::Vector{ZZRingElem})
    res = max(_ub_other, 1 + maximum(_ubx))
    for i in 1:n - 1
      _s = abs(ZZ(shift[i]))
      for j in (i + 1):n
        _s = addmul!(_s, _ubx[j], unsigned(abs(e_arr[i][j - i])))
      end
      res = max(res, _s)
    end
    return res
  end
  _center(i) = is_cvp ? ceil(ZZRingElem, abs(target[per[i]])) + 1 : ZZ(0)

  # Let y be x minus the target, so that the norm of y is at most M / D^2.
  # With q_i = R[i][1] and the coefficients r_ij = R[i][2][j - i] this norm
  # is the sum of the q_i * (y_i + sum_{j > i} r_ij * y_j)^2, hence
  #
  #   abs(y_i) <= sqrt(M / (D^2 * q_i)) + sum_{j > i} abs(r_ij) * abs(y_j),
  #
  # which bounds the coordinates from the last one on. This is cheap, and
  # usually enough. Only if the bound fails with it, the best bounds are
  # used: the maximum of y_i^2 is M / D^2 times the diagonal entry of the
  # inverse Gram matrix.
  _ubx = Vector{ZZRingElem}(undef, n)
  for i in n:-1:1
    _s = ZZ(0)
    for j in (i + 1):n
      _s = addmul!(_s, _ubx[j], unsigned(abs(e_arr[i][j - i])))
    end
    _ubx[i] = _center(i) + isqrt(floor(ZZRingElem, M // (D2_large * R[i][1]))) +
              1 + cld(_s, ZZ(b[i]))
  end
  if _ub_with(_ubx) > typemax(Int)
    _gram_inv = inv(change_base_ring(QQ, chol.gram))
    _ubx = ZZRingElem[
      _center(i) +
      isqrt(floor(ZZRingElem, M * _gram_inv[per[i], per[i]] // D2_large))
      for i in 1:n
    ]
    if _ub_with(_ubx) > typemax(Int)
      return false, nothing, nothing
    end
  end

  x = zeros(Int, n)
  if is_cvp
    ctx = FinckePohstIntCtx{Int, true}(M, n, e_arr, b, shift, doc, docp1,
                                       mu, lambda, tlob, x)
  else
    ctx = FinckePohstIntCtx{Int, false}(M, n, e_arr, b, shift, doc, docp1,
                                        mu, lambda, tlob, x)
  end
  return true, ctx, per
end

function _prepare_finckepohstint_large(gram::ZZMatrix, M::ZZRingElem,
                                       chol = CholeskyIntegralDenom(gram);
                                       target::Union{Nothing, Vector{QQFieldElem}} = nothing)
  n = nrows(gram)
  @assert n > 0
  @assert M >= 0
  @assert target === nothing || length(target) == n

  per = chol.per
  R = chol.R
  c = chol.c
  is_cvp = target !== nothing
  # See the small-integer preparation above for the D and D^2 scaling.
  D = is_cvp ? _finckepohst_target_denominator(target) : one(ZZ)
  D2 = D^2

  # Convert c to integers (they are lcm of denominators, hence integers)
  c_int = ZZRingElem[numerator(c[i]) * D2 for i in 1:n+1]

  # Compute derived integer arrays
  d = Vector{ZZRingElem}(undef, n)
  b = Vector{ZZRingElem}(undef, n)
  mu = Vector{ZZRingElem}(undef, n)
  e_arr = Vector{Vector{ZZRingElem}}(undef, n)
  shift = zeros_array(ZZ, n)
  lambda = Vector{ZZRingElem}(undef, n)
  tlob = Vector{ZZRingElem}(undef, n)
  doc = Vector{ZZRingElem}(undef, n)
  docp1 = Vector{ZZRingElem}(undef, n)

  for i in 1:n
    d[i] = lcm(c_int[i], c_int[i + 1])
  end

  for i in 1:n
    # b[i] = lcm of denominators of R[i][2]
    if isempty(R[i][2])
      b[i] = D
    else
      b[i] = D * reduce(lcm, (denominator(q) for q in R[i][2]))
    end
  end

  for i in 1:n
    # mu[i] = d[i] * R[i][1] / b[i]^2
    mu_val = d[i] * R[i][1] // (b[i]^2)
    @assert is_integer(mu_val)
    mu[i] = numerator(mu_val)

    # e[i] = vector of b[i] * R[i][2][j] for j in 1:n-i
    e_arr[i] = ZZRingElem[numerator(b[i] * R[i][2][j]) for j in 1:length(R[i][2])]

    if is_cvp
      tau = target[per[i]]
      for j in (i + 1):n
        tau += R[i][2][j - i] * target[per[j]]
      end
      @assert is_integer(b[i] * tau)
      shift[i] = numerator(b[i] * tau)
    end

    # lambda[i] = c[i] * R[i][1]
    lambda_val = c_int[i] * R[i][1]
    @assert is_integer(lambda_val)
    lambda[i] = numerator(lambda_val)

    # tlob[i] = 2 * lambda[i] / b[i]
    tlob_val, rem = divrem(2 * lambda[i], b[i])
    @assert is_zero(rem)
    tlob[i] = tlob_val

    # doc[i] = d[i] / c[i]
    doc[i] = divexact(d[i], c_int[i])

    # docp1[i] = d[i] / c[i+1]
    docp1[i] = divexact(d[i], c_int[i + 1])
  end

  x = zeros_array(ZZ, n)
  if is_cvp
    ctx = FinckePohstIntCtx{ZZRingElem, true}(M, n, e_arr, b, shift, doc,
                                              docp1, mu, lambda, tlob, x)
  else
    ctx = FinckePohstIntCtx{ZZRingElem, false}(M, n, e_arr, b, shift, doc,
                                               docp1, mu, lambda, tlob, x)
  end
  return ctx, per
end

# Core recursive enumeration. Calls f(x, norm) for each vector found.
# Ni is the remaining bound (integer), i is the current dimension (1-indexed),
# zero_so_far tracks whether all x[j] for j > i are zero (for sign reduction).
function _finckepohstint_rec!(f::F, ctx::FinckePohstIntCtx{T, CVP}, i::Int, Ni,
                        zero_so_far::Bool) where {F, T, CVP}
  Ni < 0 && return
  if i == 0
    !CVP && zero_so_far && return
    f(ctx.x, ctx.M - Ni)
    return
  end
  # Compute the scaled center
  # S = shift[i] - sum(e[i][j-i] * x[j] for j in i+1:n).
  S = CVP ? @inbounds(ctx.shift[i]) : zero(T)
  @inbounds for j in (i + 1):ctx.n
    S -= ctx.e[i][j - i] * ctx.x[j]
  end
  # Floor division toward -infinity
  @inbounds in_xi = fld(S, ctx.b[i])
  @inbounds r = mod(S, ctx.b[i])
  # Core recurrence: all integer arithmetic
  @inbounds in_Nim1 = div((Ni * ctx.docp1[i] - ctx.mu[i] * r * r), ctx.doc[i])
  @inbounds in_dNim1 = -ctx.tlob[i] * r + ctx.lambda[i]
  # Negative direction: x[i] = in_xi, in_xi-1, in_xi-2, ...
  @inbounds ctx.x[i] = in_xi
  Nim1 = in_Nim1
  dNim1 = in_dNim1
  while Nim1 >= 0
    if !CVP && zero_so_far
      @inbounds ctx.x[i] < 0 && break
      @inbounds _finckepohstint_rec!(f, ctx, i - 1, Nim1, ctx.x[i] == 0)
    else
      _finckepohstint_rec!(f, ctx, i - 1, Nim1, false)
    end
    @inbounds ctx.x[i] -= 1
    @inbounds dNim1 -= 2 * ctx.lambda[i]
    Nim1 += dNim1
  end
  # Positive direction: x[i] = in_xi+1, in_xi+2, ...
  @inbounds ctx.x[i] = in_xi + 1
  dNim1 = -in_dNim1
  Nim1 = in_Nim1 + dNim1
  while Nim1 >= 0
    if !CVP && zero_so_far
      @inbounds if ctx.x[i] >= 0
        @inbounds _finckepohstint_rec!(f, ctx, i - 1, Nim1, ctx.x[i] == 0)
      end
    else
      _finckepohstint_rec!(f, ctx, i - 1, Nim1, false)
    end
    @inbounds ctx.x[i] += 1
    @inbounds dNim1 -= 2 * ctx.lambda[i]
    Nim1 += dNim1
  end
  return
end

# Enumerate short vectors of an integral gram matrix using integer-only
# Fincke-Pohst.
#
# Returns (ok, Vector{Tuple{Vector{Int}, Int}}) where ok indicates whether
# the integer-only routine could be prepared. The second argument is always
# a Vector{Tuple{Vector{Int}, Int}}.
function _finckepohstint(gram::ZZMatrix, M::Int)
  n = nrows(gram)
  if n == 0
    return true, Tuple{Vector{Int}, Int}[]
  end

  success, ctx, per = _try_prepare_finckepohstint_small(gram, M)
  if !success
    return false, Tuple{Vector{Int}, Int}[]
  end

  result = Tuple{Vector{Int}, Int}[]

  _finckepohstint_collect!(result, ctx, nothing, per)

  return true, result
end

# Separate function to avoid closure overhead
function _finckepohstint_collect!(result::Vector{Tuple{Vector{Int}, Int}},
                            ctx::FinckePohstIntCtx,
                            U_int::Union{Nothing, Matrix{Int}},
                            per::Union{Nothing, Vector{Int}})
  n = ctx.n
  _finckepohstint_rec!(ctx, n, ctx.M, true) do x, norm
    v = Vector{Int}(undef, n)
    if per !== nothing
      @inbounds for j in 1:n
        v[per[j]] = x[j]
      end
    end
    _canonicalize_finckepohstint!(v)
    push!(result, (v, norm))
  end
end

function _canonicalize_finckepohstint!(v::Vector, l::Int = length(v))
  for i in 1:l
    if v[i] != 0
      if v[i] < 0
        @inbounds for j in i:l
          v[j] = -v[j]
        end
      end
      return v
    end
  end
  return v
end

# High-level interface matching the existing _short_vectors_gram pattern.
# Enumerates vectors v with lb <= v*G*v^t <= ub using integer-only arithmetic.
# G must be integral and positive definite with denominator already cleared.
function _short_vectors_gram_finckepohstint(G::ZZMatrix, lb::Int, ub::Int;
                                      transform::Union{Nothing, ZZMatrix} = nothing, normtype = Int)
  n = nrows(G)
  if n == 0
    return Tuple{Vector{Int}, Int}[]
  end

  success, raw = _finckepohstint(G, ub)
  if !success
    error("Asds")
    return Tuple{Vector{Int}, normtype}[]
  end

  # Filter by lower bound and apply transform
  result = Tuple{Vector{Int}, normtype}[]
  for (v, norm) in raw
    norm >= lb || continue
    _norm = (normtype === Int ? norm : normtype(norm))::normtype
    if transform !== nothing && !isone(transform)
      w = Vector{Int}(undef, n)
      @inbounds for i in 1:n
        s = 0
        for j in 1:n
          s += v[j] * Int(transform[j, i])
        end
        w[i] = s
      end
      _canonicalize_finckepohstint!(w)
      push!(result, (w, _norm))
    else
      push!(result, (v, _norm))
    end
  end
  return result
end

function __enumerate_gram_fp(T, Gi::ZZMatrix, mi, ma, a, b, c, ::Type{Int})
  @assert a === QQFieldElem
  @assert b === c === identity
  return _short_vectors_gram_finckepohstint(Gi, Int(mi), Int(ma); normtype = ZZRingElem)
end

struct _FPCallback{S, T, U, V, W, X, Z}
  result::S
  per::T
  l::U
  pp_vector::V
  pp_length::W
  n::X
  canonicalize::Bool
  elem_type::Type{Z}
end

function (f::_FPCallback{S, T, U, V, W, X, Z})(x, norm) where {S, T, U, V, W, X, Z}
  l = f.l
  if !(l isa Nothing)
    if norm < l
      return
    end
  end

  n = f.n
  per = f.per
  pp_vector = f.pp_vector
  pp_length = f.pp_length
  result = f.result

  v = Vector{Z}(undef, n)
  if per !== nothing
    @inbounds for j in 1:n
      v[per[j]] = x[j]
    end
  end
  if f.canonicalize
    _canonicalize_finckepohstint!(v)
  end
  # The norm is converted explicitly, as in the iterator: `pp_length` may
  # return a rational number where the result stores machine integers.
  N = fieldtype(eltype(result), 2)
  r = pp_length(norm)
  push!(result, (pp_vector(v), r isa N ? r : N(r)))
end

function __enumerate_gram(::Type{FinckePohstInt}, G::ZZMatrix,
                          l::Union{Int, ZZRingElem, Nothing},
                          c::Union{Int, ZZRingElem}, ::Type{NormType},
                          pp_vector::X, pp_length::Y, ::Type{ElemType};
                          chol = CholeskyIntegralDenom(G),
                          target::Union{Nothing, Vector{QQFieldElem}} = nothing) where {X, Y, ElemType, NormType}
  gram = G
  n = nrows(gram)
  if n == 0
    return Tuple{Vector{ElemType}, NormType}[]
  end

  if fits(Int, c) && begin
       success, ctx, per = _try_prepare_finckepohstint_small(gram, Int(c), chol; target)
       success
     end
    result = Tuple{Vector{ElemType}, NormType}[]
    n = ctx.n
    callback = _FPCallback(result, per, l, pp_vector, pp_length, n,
                           target === nothing, ElemType)
    _finckepohstint_rec!(callback, ctx, n, ctx.M, true)
    return result
  else
    ctx, per = _prepare_finckepohstint_large(gram, ZZ(c), chol; target)
    result = Tuple{Vector{ElemType}, NormType}[]
    _callback = _FPCallback(result, per, l, pp_vector, pp_length, n,
                            target === nothing, ElemType)
    _finckepohstint_rec!(_callback, ctx, n, ctx.M, true)
    return result
  end
end

################################################################################
#
#  Iterator version of the integral Fincke-Pohst algorithm
#
#  Converts _finckepohstint_rec! from a recursive callback to a lazy Julia
#  iterator using the same @label/@goto state machine design as LatEnumCtx in
#  Enumeration.jl.
#
################################################################################

# Per-level state arrays store exactly what is needed to resume the two-phase
# enumeration (negative direction then positive direction) at each depth.
mutable struct FinckePohstIntIterCtx{T, CVP, F1, F2, ElemType, NormType}
  ctx::FinckePohstIntCtx{T, CVP}
  per::Union{Nothing, Vector{Int}}
  l::Union{T, Nothing}          # lower bound, or nothing
  pp_vector::F1
  pp_length::F2
  Nim1::Vector{T}               # current remaining bound at each level
  dNim1::Vector{T}              # current derivative of remaining bound
  in_xi::Vector{T}              # floor value at each level (for phase switch)
  in_Nim1::Vector{T}            # initial Nim1 at entry (for phase switch)
  in_dNim1::Vector{T}           # initial dNim1 at entry (for phase switch)
  phase::Vector{Int8}           # 0 = negative direction, 1 = positive direction
  zero_so_far::Vector{Bool}     # whether all x[j] for j > i are zero at level i
  tmp_v::Vector{ElemType}       # scratch buffer for building output vector
end

function _finckepohstint_iter_ctx(ctx::FinckePohstIntCtx{T, CVP}, per, l,
                                   pp_vector::F1, pp_length::F2,
                                   Nim1, dNim1, in_xi, in_Nim1, in_dNim1,
                                   phase, zero_so_far, tmp_v::Vector{ElemType},
                                   ::Type{NormType}) where {T, CVP, F1, F2, ElemType, NormType}
  return FinckePohstIntIterCtx{T, CVP, F1, F2, ElemType, NormType}(
    ctx, per, l, pp_vector, pp_length, Nim1, dNim1, in_xi, in_Nim1,
    in_dNim1, phase, zero_so_far, tmp_v)
end

Base.eltype(::Type{FinckePohstIntIterCtx{T, CVP, F1, F2, ElemType, NormType}}) where {T, CVP, F1, F2, ElemType, NormType} =
  Tuple{Vector{ElemType}, NormType}

Base.IteratorSize(::Type{S}) where {S <: FinckePohstIntIterCtx}= Base.SizeUnknown()

# First iterate: initialise state at the top level and run state machine.
function Base.iterate(C::FinckePohstIntIterCtx{T, CVP, F1, F2, ElemType, NormType}) where {T, CVP, F1, F2, ElemType, NormType}
  ctx = C.ctx
  n   = ctx.n
  x   = ctx.x
  if n == 0
    return nothing
  end
  Nim1    = C.Nim1
  dNim1   = C.dNim1
  in_xi   = C.in_xi
  in_Nim1  = C.in_Nim1
  in_dNim1 = C.in_dNim1
  phase   = C.phase
  per     = C.per
  l       = C.l
  pp_vector   = C.pp_vector
  pp_length   = C.pp_length
  tmp_v       = C.tmp_v
  zero_so_far = C.zero_so_far
  i = n

  # ---- enter_level -------------------------------------------------------
  # Compute the state at level i given the bound Ni from the parent.
  @label enter_level
  S = CVP ? @inbounds(ctx.shift[i]) : zero(T)
  @inbounds for j in (i + 1):n
    S -= ctx.e[i][j - i] * x[j]
  end
  @inbounds xi = fld(S, ctx.b[i])
  @inbounds r  = mod(S, ctx.b[i])
  Ni = i == n ? ctx.M : @inbounds(Nim1[i + 1])
  @inbounds Nim1[i]    = div(Ni * ctx.docp1[i] - ctx.mu[i] * r * r, ctx.doc[i])
  @inbounds dNim1[i]   = -ctx.tlob[i] * r + ctx.lambda[i]
  @inbounds in_xi[i]   = xi
  @inbounds in_Nim1[i]  = Nim1[i]
  @inbounds in_dNim1[i] = dNim1[i]
  @inbounds x[i]       = xi
  @inbounds phase[i]   = zero(Int8)
  @inbounds zero_so_far[i] = !CVP && ((i == n) || (zero_so_far[i + 1] && iszero(x[i + 1])))

  # ---- try_descend -------------------------------------------------------
  # Decide whether to descend, yield, skip, or terminate, based on current
  # state at level i.
  @label try_descend
  zero_so_far_i = @inbounds zero_so_far[i]
  if @inbounds(phase[i]) == 0
    # ---- negative direction ----
    @inbounds(Nim1[i]) < 0 && @goto switch_phase
    (!CVP && zero_so_far_i && @inbounds(x[i]) < 0) && @goto switch_phase
    if i == 1
      zero_next = zero_so_far_i && @inbounds(iszero(x[1]))
      if CVP || !zero_next
        norm = ctx.M - @inbounds(Nim1[1])
        if l isa Nothing || norm >= l
          if per !== nothing
            @inbounds for j in 1:n; tmp_v[per[j]] = x[j]; end
          else
            @inbounds for j in 1:n; tmp_v[j] = x[j]; end
          end
          if !CVP
            _canonicalize_finckepohstint!(tmp_v)
          end
          return (pp_vector(tmp_v)::Vector{ElemType}, begin _r = pp_length(norm); _r isa NormType ? _r : NormType(_r) end::NormType), 1
        end
      end
      @goto update_neg
    else
      i -= 1
      @goto enter_level
    end
  else
    # ---- positive direction ----
    @inbounds(Nim1[i]) < 0 && @goto ascend
    (!CVP && zero_so_far_i && @inbounds(x[i]) < 0) && @goto update_pos
    if i == 1
      zero_next = zero_so_far_i && @inbounds(iszero(x[1]))
      if CVP || !zero_next
        norm = ctx.M - @inbounds(Nim1[1])
        if l isa Nothing || norm >= l
          if per !== nothing
            @inbounds for j in 1:n; tmp_v[per[j]] = x[j]; end
          else
            @inbounds for j in 1:n; tmp_v[j] = x[j]; end
          end
          if !CVP
            _canonicalize_finckepohstint!(tmp_v)
          end
          return (pp_vector(tmp_v)::Vector{ElemType}, begin _r = pp_length(norm); _r isa NormType ? _r : NormType(_r)end::NormType), 1
        end
      end
      @goto update_pos
    else
      i -= 1
      @goto enter_level
    end
  end

  # ---- update_neg --------------------------------------------------------
  @label update_neg
  @inbounds x[i]     -= 1
  @inbounds dNim1[i] -= 2 * ctx.lambda[i]
  @inbounds Nim1[i]  += dNim1[i]
  @goto try_descend

  # ---- switch_phase ------------------------------------------------------
  @label switch_phase
  @inbounds x[i]     = in_xi[i] + 1
  @inbounds dNim1[i] = -in_dNim1[i]
  @inbounds Nim1[i]  = in_Nim1[i] + dNim1[i]
  @inbounds phase[i] = one(Int8)
  @goto try_descend

  # ---- update_pos --------------------------------------------------------
  @label update_pos
  @inbounds x[i]     += 1
  @inbounds dNim1[i] -= 2 * ctx.lambda[i]
  @inbounds Nim1[i]  += dNim1[i]
  @goto try_descend

  # ---- ascend ------------------------------------------------------------
  @label ascend
  i += 1
  i > n && return nothing
  @inbounds(phase[i]) == 0 ? (@goto update_neg) : (@goto update_pos)
end

# Continuation iterate: resume from the saved per-level state.
# `it` is always 1 (the level at which vectors are yielded).
#
# Performance note: the hot path caches the level-1 and level-2 scalars in
# local variables. This mirrors how _finckepohstint_rec! keeps Nim1/dNim1 as
# call-stack locals (register-resident) rather than heap arrays, eliminating
# per-step array loads/stores in the most frequently revisited levels.
# The general state machine below only handles levels i >= 3; when it descends
# back to level 2 or level 1 it reloads the locals and returns to the hot path.
@inline function Base.iterate(C::FinckePohstIntIterCtx{T, CVP, F1, F2, ElemType, NormType}, it::Int) where {T, CVP, F1, F2, ElemType, NormType}
  ctx      = C.ctx
  n        = ctx.n
  x        = ctx.x
  Nim1     = C.Nim1
  dNim1    = C.dNim1
  in_xi    = C.in_xi
  in_Nim1  = C.in_Nim1
  in_dNim1 = C.in_dNim1
  phase    = C.phase
  per      = C.per
  l        = C.l
  pp_vector  = C.pp_vector
  pp_length  = C.pp_length
  tmp_v      = C.tmp_v
  zero_so_far = C.zero_so_far
  lambda   = ctx.lambda
  i = 3   # general state machine loop variable; always re-assigned before use

  # Load level-1 and level-2 state into local variables (register-promotable).
  has_level2 = n >= 2
  _N1   = @inbounds Nim1[1]
  _dN1  = @inbounds dNim1[1]
  _x1   = @inbounds x[1]
  _ph1  = @inbounds phase[1]
  _zsf1 = @inbounds zero_so_far[1]
  _lam1 = @inbounds lambda[1]
  _N2   = zero(T)
  _dN2  = zero(T)
  _x2   = zero(T)
  _ph2  = zero(Int8)
  _zsf2 = false
  _lam2 = zero(T)
  if has_level2
    _N2   = @inbounds Nim1[2]
    _dN2  = @inbounds dNim1[2]
    _x2   = @inbounds x[2]
    _ph2  = @inbounds phase[2]
    _zsf2 = @inbounds zero_so_far[2]
    _lam2 = @inbounds lambda[2]
  end

  # Resume: advance x[1] past the previously yielded position.
  if _ph1 == 0
    _x1 -= 1; _dN1 -= 2 * _lam1; _N1 += _dN1
    @goto try_neg
  else
    _x1 += 1; _dN1 -= 2 * _lam1; _N1 += _dN1
    @goto try_pos
  end

  # ---- Negative-direction hot loop at level 1 ----------------------------
  @label try_neg
  _N1 < 0 && @goto switch_phase_1
  (_zsf1 && _x1 < 0) && @goto switch_phase_1
  if !(_zsf1 && iszero(_x1))
    norm = ctx.M - _N1
    if l isa Nothing || norm >= l
      @inbounds x[1] = _x1
      @inbounds Nim1[1] = _N1; @inbounds dNim1[1] = _dN1; @inbounds phase[1] = _ph1
      if has_level2
        @inbounds x[2] = _x2
        @inbounds Nim1[2] = _N2; @inbounds dNim1[2] = _dN2; @inbounds phase[2] = _ph2
        @inbounds zero_so_far[2] = _zsf2
      end
      if per !== nothing
        @inbounds for j in 1:n; tmp_v[per[j]] = x[j]; end
      else
        @inbounds for j in 1:n; tmp_v[j] = x[j]; end
      end
      if !CVP
        _canonicalize_finckepohstint!(tmp_v)
      end
      return (pp_vector(tmp_v), pp_length(norm)), 1
    end
  end
  _x1 -= 1; _dN1 -= 2 * _lam1; _N1 += _dN1
  @goto try_neg

  # ---- Switch negative → positive direction at level 1 -------------------
  @label switch_phase_1
  _x1  = @inbounds(in_xi[1]) + 1
  _dN1 = -@inbounds(in_dNim1[1])
  _N1  = @inbounds(in_Nim1[1]) + _dN1
  _ph1 = one(Int8)

  # ---- Positive-direction hot loop at level 1 ----------------------------
  @label try_pos
  if _N1 < 0
    # Level 1 exhausted: write back and advance level 2.
    @inbounds x[1] = _x1; @inbounds Nim1[1] = _N1
    @inbounds dNim1[1] = _dN1; @inbounds phase[1] = _ph1
    n == 1 && return nothing
    _ph2 == 0 ? (@goto update_neg_2) : (@goto update_pos_2)
  end
  if !(_zsf1 && _x1 < 0)
    if !(_zsf1 && iszero(_x1))
      norm = ctx.M - _N1
      if l isa Nothing || norm >= l
        @inbounds x[1] = _x1
        @inbounds Nim1[1] = _N1; @inbounds dNim1[1] = _dN1; @inbounds phase[1] = _ph1
        if has_level2
          @inbounds x[2] = _x2
          @inbounds Nim1[2] = _N2; @inbounds dNim1[2] = _dN2; @inbounds phase[2] = _ph2
          @inbounds zero_so_far[2] = _zsf2
        end
        if per !== nothing
          @inbounds for j in 1:n; tmp_v[per[j]] = x[j]; end
        else
          @inbounds for j in 1:n; tmp_v[j] = x[j]; end
        end
        if !CVP
          _canonicalize_finckepohstint!(tmp_v)
        end
        return (pp_vector(tmp_v), pp_length(norm)), 1
      end
    end
  end
  _x1 += 1; _dN1 -= 2 * _lam1; _N1 += _dN1
  @goto try_pos

  # ---- Level-2 hot loop --------------------------------------------------
  @label try_neg_2
  _N2 < 0 && @goto switch_phase_2
  (_zsf2 && _x2 < 0) && @goto switch_phase_2
  @inbounds x[2] = _x2
  @inbounds Nim1[2] = _N2
  @inbounds zero_so_far[2] = _zsf2
  i = 1
  @goto enter_level

  @label update_neg_2
  _x2 -= 1; _dN2 -= 2 * _lam2; _N2 += _dN2
  @goto try_neg_2

  @label switch_phase_2
  _x2  = @inbounds(in_xi[2]) + 1
  _dN2 = -@inbounds(in_dNim1[2])
  _N2  = @inbounds(in_Nim1[2]) + _dN2
  _ph2 = one(Int8)

  @label try_pos_2
  if _N2 < 0
    @inbounds x[2] = _x2; @inbounds Nim1[2] = _N2
    @inbounds dNim1[2] = _dN2; @inbounds phase[2] = _ph2
    @inbounds zero_so_far[2] = _zsf2
    i = 3
    i > n && return nothing
    @inbounds(phase[i]) == 0 ? (@goto update_neg) : (@goto update_pos)
  end
  if !(_zsf2 && _x2 < 0)
    @inbounds x[2] = _x2
    @inbounds Nim1[2] = _N2
    @inbounds zero_so_far[2] = _zsf2
    i = 1
    @goto enter_level
  end

  @label update_pos_2
  _x2 += 1; _dN2 -= 2 * _lam2; _N2 += _dN2
  @goto try_pos_2

  # ---- General state machine for levels i >= 3 ---------------------------
  # Reached only when level 2 is exhausted and we need to advance higher
  # levels. When descending back to level 2 or level 1, reloads the locals
  # and returns to the corresponding hot path above.

  @label enter_level
  S = CVP ? @inbounds(ctx.shift[i]) : zero(T)
  @inbounds for j in (i + 1):n
    S -= ctx.e[i][j - i] * x[j]
  end
  @inbounds xi = fld(S, ctx.b[i])
  @inbounds r  = mod(S, ctx.b[i])
  Ni = i == n ? ctx.M : @inbounds(Nim1[i + 1])
  @inbounds Nim1[i]    = div(Ni * ctx.docp1[i] - ctx.mu[i] * r * r, ctx.doc[i])
  @inbounds dNim1[i]   = -ctx.tlob[i] * r + lambda[i]
  @inbounds in_xi[i]   = xi
  @inbounds in_Nim1[i]  = Nim1[i]
  @inbounds in_dNim1[i] = dNim1[i]
  @inbounds x[i]       = xi
  @inbounds phase[i]   = zero(Int8)
  @inbounds zero_so_far[i] = !CVP && ((i == n) || (zero_so_far[i + 1] && iszero(x[i + 1])))
  if i == 2
    # Returning to level 2: reload locals and re-enter the hot path.
    _x2   = xi
    _N2   = @inbounds Nim1[2]
    _dN2  = @inbounds dNim1[2]
    _ph2  = zero(Int8)
    _zsf2 = @inbounds zero_so_far[2]
    @goto try_neg_2
  elseif i == 1
    # Returning to level 1: reload locals and re-enter the hot path.
    _x1   = xi
    _N1   = @inbounds Nim1[1]
    _dN1  = @inbounds dNim1[1]
    _ph1  = zero(Int8)
    _zsf1 = @inbounds zero_so_far[1]
    @goto try_neg
  end

  @label try_descend
  zero_so_far_i = @inbounds zero_so_far[i]
  if @inbounds(phase[i]) == 0
    @inbounds(Nim1[i]) < 0 && @goto switch_phase
    (zero_so_far_i && @inbounds(x[i]) < 0) && @goto switch_phase
    i -= 1
    @goto enter_level
  else
    @inbounds(Nim1[i]) < 0 && @goto ascend
    (zero_so_far_i && @inbounds(x[i]) < 0) && @goto update_pos
    i -= 1
    @goto enter_level
  end

  @label update_neg
  @inbounds x[i]     -= 1
  @inbounds dNim1[i] -= 2 * lambda[i]
  @inbounds Nim1[i]  += dNim1[i]
  @goto try_descend

  @label switch_phase
  @inbounds x[i]     = in_xi[i] + 1
  @inbounds dNim1[i] = -in_dNim1[i]
  @inbounds Nim1[i]  = in_Nim1[i] + dNim1[i]
  @inbounds phase[i] = one(Int8)
  @goto try_descend

  @label update_pos
  @inbounds x[i]     += 1
  @inbounds dNim1[i] -= 2 * lambda[i]
  @inbounds Nim1[i]  += dNim1[i]
  @goto try_descend

  @label ascend
  i += 1
  i > n && return nothing
  @inbounds(phase[i]) == 0 ? (@goto update_neg) : (@goto update_pos)
end

# Dispatch hook: create a FinckePohstIntIterCtx for the given gram matrix.
# Tries the small (Int) path first; falls back to the large (ZZRingElem) path.
function __enumerate_gram(::Type{FinckePohstIntIterCtx}, G::ZZMatrix,
                          l::Union{Int, ZZRingElem, Nothing},
                          c::Union{Int, ZZRingElem}, ::Type{NormType},
                          pp_vector::F1, pp_length::F2, ::Type{ElemType};
                          chol = CholeskyIntegralDenom(G),
                          target::Union{Nothing, Vector{QQFieldElem}} = nothing) where {F1, F2, ElemType, NormType}
  n = nrows(G)
  if n == 0
    if target === nothing
      dummy = FinckePohstIntCtx{Int, false}(0, 0, Vector{Vector{Int}}(),
        Int[], Int[], Int[], Int[], Int[], Int[], Int[], Int[])
    else
      dummy = FinckePohstIntCtx{Int, true}(0, 0, Vector{Vector{Int}}(),
        Int[], Int[], Int[], Int[], Int[], Int[], Int[], Int[])
    end
    return _finckepohstint_iter_ctx(dummy, nothing, nothing, pp_vector, pp_length,
      Int[], Int[], Int[], Int[], Int[], Int8[], Bool[], Vector{ElemType}(), NormType)
  end
  if fits(Int, c) && begin
       success, ctx, per = _try_prepare_finckepohstint_small(G, Int(c), chol; target)
       success
     end
    _l = l isa Nothing ? nothing : Int(l)
    return _finckepohstint_iter_ctx(
      ctx, per, _l, pp_vector, pp_length,
      zeros(Int, n), zeros(Int, n), zeros(Int, n),
      zeros(Int, n), zeros(Int, n), zeros(Int8, n), falses(n),
      Vector{ElemType}(undef, n), NormType)
  else
    ctx, per = _prepare_finckepohstint_large(G, ZZ(c), chol; target)
    _l = l isa Nothing ? nothing : ZZ(l)
    return _finckepohstint_iter_ctx(
      ctx, per, _l, pp_vector, pp_length,
      zeros_array(ZZ, n), zeros_array(ZZ, n), zeros_array(ZZ, n),
      zeros_array(ZZ, n), zeros_array(ZZ, n), zeros(Int8, n), falses(n),
      Vector{ElemType}(undef, n), NormType)
  end
end
