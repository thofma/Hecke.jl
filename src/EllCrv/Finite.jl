################################################################################
#
#          EllipticCurve/Finite.jl : Elliptic curves over finite fields
#
################################################################################

################################################################################
#
#  Random point
#
################################################################################

Random.gentype(::Type{EllipticCurve{T}}) where {T} = EllipticCurvePoint{T}

@doc raw"""
    rand(E::EllipticCurve) -> EllipticCurvePoint

Return a random point on the elliptic curve $E$ defined over a finite field,
uniformly distributed.
"""
function rand(rng::AbstractRNG, Esp::Random.SamplerTrivial{<:EllipticCurve})
  # Algorithm 6 of Miller, "The Weil Pairing, and Its Efficient Calculation",
  # DOI: 10.1007/s00145-004-0315-8
  E = Esp[]
  R = base_field(E)
  q = order(R)
  # Each pass returns a point with probability #E(R)/(2(q + 1)). By Hasse's
  # theorem this is at least 1/10 (q = 4 and one point), so the loop ends with
  # probability 1.
  while true
    # x is infinity or an element of R, each with probability 1/(q + 1)
    if iszero(rand(rng, 0:q))
      points = [infinity(E)]
    else
      points = points_with_x_coordinate(E, rand(rng, R))
    end
    # At most two points lie above x, and each is returned with probability
    # 1/2: if there is only one (P = -P), x is rejected with probability 1/2.
    i = rand(rng, 1:2)
    i <= length(points) && return points[i]
  end
end

################################################################################
#
#  Points with given x-coordinate
#
################################################################################

function points_with_x_coordinate(E::EllipticCurve{T},
                                  x) where T <: FinFieldElem
  R = base_field(E)
  # the square below cannot be completed: use the general method
  if characteristic(R) == 2
    return invoke(points_with_x_coordinate, Tuple{EllipticCurve, Any}, E, x)
  end
  x = R(x)
  a1, a2, a3, a4, a6 = a_invariants(E)
  # y^2 + h*y = g is (2*y + h)^2 = d
  h = a1*x + a3
  g = ((x + a2)*x + a4)*x + a6
  d = h^2 + 4*g
  # d is a square if and only if its norm to the prime field is one. In a
  # proper extension this test costs much less than the search for a root.
  # The other types of finite fields have no norm with values in the prime
  # field.
  if R isa FqField && absolute_degree(R) > 1 && !is_square(absolute_norm(d))
    return EllipticCurvePoint{T}[]
  end
  fl, s = is_square_with_sqrt(d)
  fl || return EllipticCurvePoint{T}[]
  y = (s - h)//2
  P = E([x, y]; check = false)
  return is_zero(s) ? [P] : [P, E([x, -y - h]; check = false)]
end

################################################################################
#
#  Arithmetic modulo a word-size prime in Montgomery form
#
################################################################################

# With R = 2^Sys.WORD_SIZE, a residue x modulo an odd p < R is stored as xR mod
# p, so that a product needs no division by p (Galbraith, "Mathematics of
# Public Key Cryptography", Section 2.5).
struct _MontgomeryModulus
  p::UInt
  pinv::UInt # p^-1 mod R
  r2::UInt   # R^2 mod p

  function _MontgomeryModulus(p::UInt)
    # p is its own inverse modulo 8, and each step doubles the number of
    # correct bits: 3, 6, 12, 24, 48, 96
    pinv = p
    for _ in 1:5
      pinv *= 2 - p * pinv
    end
    r = -p % p
    return new(p, pinv, (widemul(r, r) % p) % UInt)
  end
end

struct _MontgomeryElem
  x::UInt
  m::_MontgomeryModulus
end

# xy/R mod p for x, y < p: xy - qp with q = xy p^-1 mod R is divisible by R,
# and as xy and qp are both below pR, the quotient lies between -p and p
@inline function _montgomery_mul(x::UInt, y::UInt, m::_MontgomeryModulus)
  t = widemul(x, y)
  q = (t % UInt) * m.pinv
  a = (t >> Sys.WORD_SIZE) % UInt
  b = (widemul(q, m.p) >> Sys.WORD_SIZE) % UInt
  return ifelse(a >= b, a - b, a - b + m.p)
end

_to_montgomery(x::UInt, m::_MontgomeryModulus) =
  _MontgomeryElem(_montgomery_mul(x, m.r2, m), m)

_from_montgomery(a::_MontgomeryElem) = _montgomery_mul(a.x, UInt(1), a.m)

@inline function +(a::_MontgomeryElem, b::_MontgomeryElem)
  d = a.m.p - b.x
  return _MontgomeryElem(ifelse(a.x >= d, a.x - d, a.x + b.x), a.m)
end

@inline function -(a::_MontgomeryElem, b::_MontgomeryElem)
  d = a.x - b.x
  return _MontgomeryElem(ifelse(a.x >= b.x, d, d + a.m.p), a.m)
end

-(a::_MontgomeryElem) = zero(a) - a

@inline function *(a::_MontgomeryElem, b::_MontgomeryElem)
  return _MontgomeryElem(_montgomery_mul(a.x, b.x, a.m), a.m)
end

*(n::Int, a::_MontgomeryElem) = _to_montgomery(mod(n, a.m.p), a.m) * a

# immutable, so the in-place operations return new elements
mul!(::_MontgomeryElem, a::_MontgomeryElem, b::_MontgomeryElem) = a * b
add!(::_MontgomeryElem, a::_MontgomeryElem, b::_MontgomeryElem) = a + b
sub!(::_MontgomeryElem, a::_MontgomeryElem, b::_MontgomeryElem) = a - b

iszero(a::_MontgomeryElem) = iszero(a.x)

zero(a::_MontgomeryElem) = _MontgomeryElem(UInt(0), a.m)

one(a::_MontgomeryElem) = _MontgomeryElem(-a.m.p % a.m.p, a.m)

function inv(a::_MontgomeryElem)
  x = @ccall libflint.n_invmod(_from_montgomery(a)::UInt, a.m.p::UInt)::UInt
  return _to_montgomery(x, a.m)
end

################################################################################
#
#  Scalar multiplication
#
################################################################################

# The formulas below are those of Cohen, Miyaji and Ono, "Efficient elliptic
# curve exponentiation using mixed coordinates" (ASIACRYPT 1998, 51-65), for a
# curve y^2 = x^3 + a*x + b over a field of characteristic > 3. In Jacobian
# coordinates (X, Y, Z) is the point (X/Z^2, Y/Z^3), and the point at infinity
# if Z = 0. The functions with ! overwrite the coordinates they are given and
# the buffers t, and return the new coordinates.

# 2(X, Y, Z), given W = a*Z^4, as (X3, Y3, Z3, U) with U = 8Y^4, for which
# a*Z3^4 = 2*U*W (their modified Jacobian coordinates, formula (10)). If Z = 0
# or Y = 0, then Z3 = 0, as it should be.
@inline function _jacobian_double!(X::T, Y::T, Z::T, W::T,
                                   t::NTuple{4, T}) where {T}
  YY, S, M, U = t
  YY = mul!(YY, Y, Y)
  S = mul!(S, X, YY)
  S = add!(S, S, S)
  S = add!(S, S, S)
  Z = mul!(Z, Y, Z)
  Z = add!(Z, Z, Z)
  U = mul!(U, YY, YY)
  U = add!(U, U, U)
  U = add!(U, U, U)
  U = add!(U, U, U)
  # M = 3X^2 + W; YY is not needed any more
  M = mul!(M, X, X)
  YY = add!(YY, M, M)
  M = add!(M, M, YY)
  M = add!(M, M, W)
  # X3 = M^2 - 2S, Y3 = M(S - X3) - U
  X = mul!(X, M, M)
  X = sub!(X, X, S)
  X = sub!(X, X, S)
  S = sub!(S, S, X)
  Y = mul!(Y, M, S)
  Y = sub!(Y, Y, U)
  return X, Y, Z, U
end

# (X, Y, Z) + (x, y) (formula (5) with Z2 = 1). If the points are inverse to
# each other, then H = 0 and so Z3 = 0, as it should be. If they are equal, then
# H = r = 0, the formula does not apply and (x, y) is doubled.
@inline function _jacobian_add_affine!(X::T, Y::T, Z::T, x::T, y::T, a::T,
                                       t::NTuple{4, T}) where {T}
  iszero(Z) && return deepcopy(x), deepcopy(y), one(x)
  r, H, V, HHH = t
  # H = xZ^2 - X, r = yZ^3 - Y
  r = mul!(r, Z, Z)
  H = mul!(H, x, r)
  H = sub!(H, H, X)
  r = mul!(r, Z, r)
  r = mul!(r, y, r)
  r = sub!(r, r, Y)
  if iszero(H) && iszero(r)
    X, Y, Z, _ = _jacobian_double!(deepcopy(x), deepcopy(y), one(x), a, t)
    return X, Y, Z
  end
  Z = mul!(Z, Z, H)
  # V is H^2 first, then XH^2
  V = mul!(V, H, H)
  HHH = mul!(HHH, H, V)
  V = mul!(V, X, V)
  # X3 = r^2 - H^3 - 2V, Y3 = r(V - X3) - YH^3
  X = mul!(X, r, r)
  X = sub!(X, X, HHH)
  X = sub!(X, X, V)
  X = sub!(X, X, V)
  V = sub!(V, V, X)
  V = mul!(V, r, V)
  HHH = mul!(HHH, Y, HHH)
  Y = sub!(Y, V, HHH)
  return X, Y, Z
end

_bit(n::Integer, i::Int) = isodd(n >> i)
_bit(n::ZZRingElem, i::Int) = tstbit(n, i)

# k(x, y) in Jacobian coordinates, for k > 0 and a point of
# y^2 = x^3 + a*x + b. The digit of 2^(i - 1) in the non-adjacent form of k is
# the difference of the bits i of 3k and k (Galbraith, "Mathematics of Public
# Key Cryptography", Lemma 11.1.4). As in Section 3.4 of the paper above, with
# (x, y) the only precomputed point, W = a*Z^4 is kept from one doubling to the
# next and computed anew after an addition.
function _jacobian_multiple(k::Union{Integer, ZZRingElem}, x::T, y::T,
                            a::T) where {T}
  h = 3 * k
  yneg = -y
  t = (zero(x), zero(x), zero(x), zero(x))
  X, Y, Z, W = deepcopy(x), deepcopy(y), one(x), deepcopy(a)
  for i in (nbits(h) - 2):-1:1
    X, Y, Z, U = _jacobian_double!(X, Y, Z, W, t)
    hi, ki = _bit(h, i), _bit(k, i)
    if hi == ki
      if i > 1
        W = mul!(W, U, W)
        W = add!(W, W, W)
      end
    else
      X, Y, Z = _jacobian_add_affine!(X, Y, Z, x, hi ? y : yneg, a, t)
      if i > 1
        W = mul!(W, Z, Z)
        W = mul!(W, W, W)
        W = mul!(W, a, W)
      end
    end
  end
  return X, Y, Z
end

# (true, x', y') with (x', y') = k(x, y) for k > 0 and a point of the curve with
# invariants a1, a2, a3, a4 over a field of characteristic > 3, or (false, x, y)
# if the multiple is the point at infinity.
function _multiple_by_jacobian_coordinates(k, x::T, y::T, short::Bool,
                                           (a1, a2, a3, a4)::NTuple{4, T}
                                           ) where {T}
  if short
    X, Y, Z = _jacobian_multiple(k, x, y, a4)
    iszero(Z) && return false, x, y
    zi = inv(Z)
    zi2 = zi * zi
    return true, X * zi2, Y * (zi2 * zi)
  end
  # (x, y) -> (36x + 3b2, 108(2y + a1*x + a3)) maps the curve to
  # y^2 = x^3 - 27c4*x - 54c6 (Silverman, "The Arithmetic of Elliptic Curves",
  # Section III.1)
  b2 = a1 * a1 + 4 * a2
  c4 = b2 * b2 - 24 * (a1 * a3 + 2 * a4)
  X, Y, Z = _jacobian_multiple(k, 36 * x + 3 * b2,
                               108 * (2 * y + a1 * x + a3), -(27 * c4))
  iszero(Z) && return false, x, y
  # the way back, with s = 1/6
  zi = inv(6 * Z)
  s = Z * zi
  zi2 = zi * zi
  x3 = X * zi2 - 3 * (b2 * (s * s))
  return true, x3, Y * (zi2 * zi) - 3 * (s * (a1 * x3 + a3))
end

_lift_to_word(x::fpFieldElem) = data(x)
_lift_to_word(x::FqFieldElem) = UInt(lift(ZZ, x))

_is_word_size_prime_field(K) = false
_is_word_size_prime_field(K::fpField) = true
_is_word_size_prime_field(K::FqField) =
  absolute_degree(K) == 1 && fits(UInt, characteristic(K))

# Whether n * P is computed in Jacobian coordinates: over a finite field of
# characteristic > 3, unless n is so small that the inversions saved do not make
# up for the one at the end (by experiment: up to 3 in absolute value, and up to
# 1 where residues are single words).
_use_jacobian_coordinates(K, n) = false

function _use_jacobian_coordinates(K::FinField, n)
  b = _is_word_size_prime_field(K) ? 1 : 3
  return !(-b <= n <= b) && characteristic(K) > 3
end

# R <- nP for n != 0 over a finite field of characteristic > 3
function _mul_jacobian!(R::EllipticCurvePoint{T}, n::Union{Integer, ZZRingElem},
                        P::EllipticCurvePoint{T}) where {T <: FinFieldElem}
  if is_infinite(P)
    R.is_infinite = true
    return R
  end
  E = parent(P)
  K = base_field(E)
  invariants = a_invariants(E)[1:4]
  # 3n must not overflow
  k = typemin(Int) <= n <= typemax(Int) ? abs(widen(Int(n))) : abs(ZZ(n))
  if _is_word_size_prime_field(K)
    m = _MontgomeryModulus(UInt(characteristic(K)))
    into_montgomery(c) = _to_montgomery(_lift_to_word(c), m)
    finite, u, v = _multiple_by_jacobian_coordinates(
      k, into_montgomery(P[1]), into_montgomery(P[2]), E.short,
      map(into_montgomery, invariants))
    x, y = K(_from_montgomery(u)), K(_from_montgomery(v))
  else
    finite, x, y = _multiple_by_jacobian_coordinates(k, P[1], P[2], E.short,
                                                     invariants)
  end
  R.is_infinite = !finite
  if finite
    R.coordx = x
    R.coordy = y
    n < 0 && neg!(R, R)
  end
  return R
end

################################################################################
#
#  Point order
#
################################################################################

function _point_order_from_multiple(P::EllipticCurvePoint{<:FinFieldElem}, M::ZZRingElem, facM::Fac{ZZRingElem})
  ord = ZZ(1)

  for (p, e) in facM
    Q = divexact(M, p^e)*P
    while !is_infinite(Q)
      ord *= p
      Q = p * Q
    end
  end

  return ord
end

# Heuristic field-size threshold for BSGS.
# Up to this field size, `order(E)` counts points with BSGS
#   (unless a special-case method applies) and with Schoof otherwise.
# If the curve order is not cached, order(P) uses point BSGS up to this threshold;
# above it, it computes and factors the curve order.
# NOTE: this is same threshold that PARI/GP uses, but they have SEA implemented,
#   so this threshold is still conservative
const _BSGS_MAX_FIELD_SIZE = ZZ(2)^56

# d is known divisor of the *group* order
function _point_order_bsgs(P_in::EllipticCurvePoint{<:FinFieldElem}, d::ZZRingElem)
  is_infinite(P_in) && return ZZ(1)

  R = base_field(parent(P_in))
  p = characteristic(R)
  p == 0 && error("Base field must be finite")
  q = order(R)

  # Initially we have Hasse interval, which is centered at q+1
  # We set m = ceil(q^{1/4}) (half of the square root of interval length)
  #   and use stride 2m for giant steps
  # |E| = q + 1 - t, so the center is Q = [q+1]P = [t]P
  # Let H = [2m]P
  # Baby steps: we compute [j]P for j = 0..m
  # Giant steps: for k = -m..m check if Q + [k]H is +- [j]P
  # Note that we check both plus and minus, effectively having 2m+1 baby steps
  # So for a giant step k we check if t = +-j - 2m*k
  # Each such window is of length 2m + 1: consecutive windows overlap at one value
  # and in total we check 4m^2 values: we need 4*m^2 >= 4*sqrt(q)
  #
  # If a divisor d of group order is known, we can further optimize search:
  #   we consider [d]P instead: its order divides |E|/d
  # Thus we can shrink our search interval:
  # [L, R] -> [floor(L/d), ceil(R/d)]
  # We still want to have a centered search:
  #   center = (q+1)/d, and Q = center * [d]P
  # Half-width of original interval is bounded by 2*floor(sqrt(q)) + 2
  # After scaling by d, it is bound by 1 + (2*floor(sqrt(q)) + 2) / d
  # This gives us a bound for m^2
  local P, center, m_zz
  if d > 1
    P = d*P_in
    is_infinite(P) && return _point_order_from_multiple(P_in, d, factor(d))
    center = div(q + 1, d)
    m_zz = 1 + isqrt(1 + div(2*isqrt(q) + 2, d))
  else
    P = P_in
    center = q + 1
    m_zz = 1 + isqrt(isqrt(q))
  end

  # we need to allocate m baby steps, if m doesn't fit into Int we have no chance to do so
  !fits(Int, m_zz) && error("Elliptic curve group order is too large for BSGS")
  m = Int(m_zz)

  Q = center*P

  # Baby steps: j*P for j = 0..m
  baby = Dict{typeof(P), Int}()
  S = infinity(parent(P))
  for j in 0:m
    baby[S] = j
    S = S + P
  end

  # Giant steps: we use stride H = (2m)*P, and check if Q + [k]H is a baby step
  stride = 2*m_zz
  H = stride*P
  M = ZZ(0)

  Snew = Q - m*H
  for k in -m:m
    j = get(baby, Snew, -1)
    if j >= 0
      M = center + stride*k - j
      !is_zero(M) && break # non-trivial multiple of order
    end

    j = get(baby, -Snew, -1)
    if j >= 0
      M = center + stride*k + j
      !is_zero(M) && break # non-trivial multiple of order
    end

    Snew = Snew + H
  end

  @assert !is_zero(M) "BSGS failed to find a multiple of the order"

  # TODO: we should combine factorizations
  if d > 1
    M = M*d
  end
  return _point_order_from_multiple(P_in, M, factor(M))
end

@doc raw"""
    elem_order_bsgs(P::EllipticCurvePoint) -> ZZRingElem

Calculate the order of a point $P$ on an elliptic curve given over a finite
field using Baby-step Giant-step (BSGS).
"""
function elem_order_bsgs(P::EllipticCurvePoint{T}) where T<:FinFieldElem
  return _point_order_bsgs(P, ZZ(1))
end

@doc raw"""
    order(P::EllipticCurvePoint, [fac::Fac{ZZRingElem}]) -> ZZRingElem

Given a point $P$ on an elliptic curve $E$ over a finite field, return the order
of this point.

Optionally, one can supply the factorization of a multiple of the point order,
for example the order of $E$.

# Examples

```jldoctest
julia> E = elliptic_curve(GF(101), [1, 2]);

julia> P = E([17, 65]);

julia> order(P)
100

julia> fac = factor(order(E))
2^2 * 5^2

julia> order(P, fac)
100
```
"""
function order(P::EllipticCurvePoint{T}) where T<:FinFieldElem
  is_infinite(P) && return ZZ(1)

  E = parent(P)
  if has_attribute(E, :order) || order(base_field(E)) > _BSGS_MAX_FIELD_SIZE
    return _order_elem_via_fac(P)
  end
  return elem_order_bsgs(P)
end

function order(P::EllipticCurvePoint{T}, fac::Fac{ZZRingElem}) where T<:FinFieldElem
  is_infinite(P) && return ZZ(1)

  return _point_order_from_multiple(P, evaluate(fac), fac)
end

function _order_elem_via_fac(P::EllipticCurvePoint{<:FinFieldElem})
  E = parent(P)
  return _point_order_from_multiple(P, order(E), _order_factored(E))
end

################################################################################
#
#  Supersingular Elliptic Curves
#
################################################################################


# The j-invariants of the elliptic curves with complex multiplication by an
# imaginary quadratic order of class number 1, with the discriminant of the
# order, as in Table 3.1.1 of He-Korpal-Tran-Vincent, arXiv:2503.03478.
const _CLASS_NUMBER_ONE_J_INVARIANTS = (
  (-3, 0), (-4, 1728), (-7, -3375), (-8, 8000), (-11, -32768), (-12, 54000),
  (-16, 287496), (-19, -884736), (-27, -12288000), (-28, 16581375),
  (-43, -884736000), (-67, -147197952000), (-163, -262537412640768000))

@doc raw"""
    is_supersingular(E::EllipticCurve{T}) where T <: FinFieldElem

Returns `true` when the elliptic curve is supersingular and `false` otherwise,
by Algorithm 2 of [Sut12](@cite), with the optimization of section 5.1 there
when the $j$-invariant lies in the prime field. The result is proven to be
correct.
"""
function is_supersingular(E::EllipticCurve{T}) where T <: FinFieldElem
  K = base_field(E)

  p = characteristic(K)
  j = j_invariant(E)

  p <= 3 && return iszero(j)
  # For p > 3, the reduction of an elliptic curve with complex multiplication by
  # an order of discriminant d is supersingular if and only if p does not split
  # in Q(sqrt(d)) (Deuring; Lang, Elliptic Functions, Chapter 13, Theorem 12),
  # and whether E is supersingular depends only on j.
  for (d, jd) in _CLASS_NUMBER_ONE_J_INVARIANTS
    j == jd && return kronecker_symbol(ZZ(d), p) != 1
  end

  jp = j^p
  # supersingular j-invariants are in F_{p^2}, as is all of K if its degree is
  # at most 2
  absolute_degree(K) > 2 && jp^p != j && return false

  if jp == j
    F = prime_field(K)
    jF = F(lift(ZZ, absolute_coordinates(j)[1]))
    return _is_supersingular_prime_field(jF)
  end
  # p is the characteristic of K, so it is prime
  L = finite_field(p, 2; check = false)[1]
  Lx, X = polynomial_ring(L, :X; cached = false)

  # j is a root of X^2 - (j + j^p)*X + j^(p + 1), whose coefficients lie in F_p.
  # Conjugate j-invariants are both supersingular or both ordinary, so we need any conjugate
  jt = L(lift(ZZ, absolute_coordinates(j + jp)[1]))
  jn = L(lift(ZZ, absolute_coordinates(j * jp)[1]))
  jL = first(roots(X^2 - jt*X + jn))

  # The edges of the 2-isogeny graph are counted with multiplicity, so jL has
  # three neighbours if Phi_2(jL, X) has three roots counted so. A repeated
  # root gives the same paths twice, so each is followed once.
  a, b, c = _modular_polynomial_2(jL)
  rts = roots_with_multiplicities(X^3 + a*X^2 + b*X + c)
  sum(last, rts; init = 0) < 3 && return false
  js = first.(rts)

  # in Sutherland's paper the path length is checked up to floor( log_2(p) ) + 1
  # which is exactly the bitlength of p
  previous = fill(jL, length(js))
  for _ in 1:nbits(p)
    for i in eachindex(js)
      step = _next_2_isogeny_step(js[i], previous[i])
      step === nothing && return false
      previous[i] = js[i]
      js[i] = first(step)
    end
  end
  return true
end

# Algorithm 2 of [Sut12] for j in the prime field F = F_p, with the
# optimization of section 5.1 there: the paths are walked in G_2(F_p) until one
# reaches a vertex with only one neighbour in F_p; that path alone goes on in
# G_2(F_{p^2}), since if E is ordinary, the edges leaving F_p from that vertex
# descend. F_{p^2} is constructed only then.
function _is_supersingular_prime_field(j::FinFieldElem)
  F = parent(j)
  p = characteristic(F)
  m = nbits(p)
  Fx, X = polynomial_ring(F, :X; cached = false)
  a, b, c = _modular_polynomial_2(j)
  rts = roots_with_multiplicities(X^3 + a*X^2 + b*X + c)
  # irreducible over F_p, so also over F_{p^2}: j has fewer than 3 neighbours
  isempty(rts) && return false
  if length(rts) == 1 && rts[1][2] == 1
    # j has one neighbour in F_p
    back, cur = rts[1][1], j
  else
    # all three neighbours of j are in F_p
    js = first.(rts)
    previous = fill(j, length(js))
    k = 0
    for _ in 1:m
      for i in eachindex(js)
        step = _next_2_isogeny_step(js[i], previous[i])
        if step === nothing
          k = i
          break
        end
        previous[i] = js[i]
        js[i] = first(step)
      end
      k > 0 && break
    end
    # every path has length m + 1, as in Algorithm 2
    k == 0 && return true
    back, cur = previous[k], js[k]
  end
  # cur has the one neighbour back in F_p; go on through one of the other two
  # in F_{p^2}, where p, the characteristic of F, is prime
  L = finite_field(p, 2; check = false)[1]
  back, cur = L(lift(ZZ, back)), L(lift(ZZ, cur))
  for _ in 0:m
    step = _next_2_isogeny_step(cur, back)
    step === nothing && return false
    back, cur = cur, first(step)
  end
  return true
end

# The coefficients (a, b, c) of Phi_2(y, X) = X^3 + a*X^2 + b*X + c, the
# classical modular polynomial of level 2 with one variable specialised at y.
function _modular_polynomial_2(y::FinFieldElem)
  y2 = y * y
  return (-y2 + 1488 * y - 162000,
          1488 * y2 + 40773375 * y + 8748000000,
          y2 * y - 162000 * y2 + 8748000000 * y - 157464000000000)
end

# The two roots of Phi_2(j, X)/(X - back) in the field of j, or `nothing` if
# they do not lie in it, for a root `back` of Phi_2(j, X): one step of a path
# in the 2-isogeny graph that does not go back [Sut12, Algorithm 2, step 5],
# by the quadratic formula as in section 4.2 there, for odd characteristic.
function _next_2_isogeny_step(j::T, back::T) where T <: FinFieldElem
  # Phi_2(j, X) = (X - back) * (X^2 + q1*X + q0)
  a, b, _ = _modular_polynomial_2(j)
  q1 = a + back
  q0 = b + back * q1
  fl, s = is_square_with_sqrt(q1^2 - 4*q0)
  fl || return nothing
  return (divexact(-q1 + s, 2), divexact(-q1 - s, 2))
end

@doc raw"""
    is_ordinary(E::EllipticCurve{T}) where T <: FinFieldElem

Returns `true` when the elliptic curve is ordinary and `false` otherwise.
"""
function is_ordinary(E::EllipticCurve{T}) where T <: FinFieldElem
  return !is_supersingular(E)
end

#Following Identifying supersingular elliptic curves - Andrew V. Sutherland
@doc raw"""
    is_probable_supersingular(E::EllipticCurve{T}) where T <: FinFieldElem

Uses a probabilistic algorithm to test whether $E$ is supersingular.
A return value of `false` constitutes a proof that the curve $E$ is ordinary.
A return value of `true` indicates that the curve $E$ is supersingular with high probability,
but it does not prove that $E$ is supersingular.
"""
function is_probable_supersingular(E::EllipticCurve{T}) where T <: FinFieldElem
  j = j_invariant(E)
  K = base_field(E)
  p = characteristic(K)

  local degj::Int

  if degree(K) == 1
    degj = 1
  else
    degj = degree(minpoly(j))
  end

  if degj == 1
    return monte_carlo_test(E, p+1)
  elseif degj == 2
    return monte_carlo_test(E, p+1) || monte_carlo_test(E, p-1)
  else
    return false
  end
end

function monte_carlo_test(E, n)
  E_O = infinity(E)

  for i in (1:10)
    P = rand(E)
    if n*P != E_O
      return false
    end
  end

  return true
end

# Inspired from Sage implementation in ell_finite_field.py
@doc raw"""
    supersingular_polynomial(p::IntegerUnion)

Returns the polynomial whose roots correspond to j-invariants
of supersingular elliptic curves of characteristic p.
"""
function supersingular_polynomial(p::IntegerUnion)
  _p = ZZRingElem(p)
  K = GF(_p)
  KJ, J = polynomial_ring(K, "J")
  if _p < 3
    return J
  end

  m = divexact((_p -1 ), 2)
  KXT, (X, T) = polynomial_ring(K, ["X", "T"], cached = false)
  H = sum(elem_type(KXT)[binomial(m, i)^2 *T^i for i in 0:m])
  F = T^2 * (T - 1)^2 * X - 256 * (T^2 - T + 1)^3
  R = resultant(F, H, 2)
  factors = factor(evaluate(R, [J, zero(KJ)]))
  S = elem_type(KJ)[f for (f, e) in factors]
  R = prod(S; init = one(KJ))
  return R
end

################################################################################
#
#  Group structure
#
################################################################################

# return (m, d) and (P, Q) such that d divides m, P, Q generate E(K),
# P has order m = lcm(d, m) = exp(E(K)), and
# E(K) = Z/d x Z/m.
#
# If m = 1, return [1], []
# If m != 1, d = 1, return [m], [P] (cyclic)
# If m != 1, d != 1, return [m, d], [P, Q]
#
# Not that Q does not necessarily has order d, nor that
# E(K) = <P> x <Q>
#
# Algorithm 2 from
# "The Weil Pairing, and Its Efficient Calculation", Victor S. Miller
# J. Cryptology (2004) 17: 235–261
# DOI: 10.1007/s00145-004-0315-8
#
#
@attr Tuple{Vector{ZZRingElem}, Vector{EllipticCurvePoint{T}}} function _grp_struct_with_gens(E::EllipticCurve{T}) where {T <: FinFieldElem}
  N = order(E)
  K = base_field(E)
  # TODO:
  # we do not have a multiplicative_order for field elements, so go
  # via disc_log :(
  A, AtoK = unit_group(K)
  f = _order_factored(E)

  if is_one(order(E))
    return ZZRingElem[], elem_type(E)[]
  end

  while true
    P, Q = rand(E), rand(E)
    s = _order_elem_via_fac(P)
    t = _order_elem_via_fac(Q)
    m = lcm(s, t)
    zeta = weil_pairing(P, Q, Int(m))
    d = order(AtoK\(zeta))
    if m*d == N
      if s != m && t != m
        continue
      end

      if t == m
        P, Q = Q, P
      end

      @assert Hecke._order_elem_via_fac(P) == m

      if is_one(m)
        return [m], typeof(P)[]
      elseif is_one(d)
        return [m], [P]
      else
        return [m, d], [P, Q]
      end
    end
  end
end

@doc raw"""
    gens(E::EllipticCurve{<:FinFieldElem}) -> Vector{EllipticCurvePoint}

Return a list of generators of the group of rational points on $E$.

# Examples

```jldoctest; filter = r"\(.*"
julia> E = elliptic_curve(GF(101, 2), [1, 2]);

julia> gens(E)
2-element Vector{EllipticCurvePoint{FqFieldElem}}:
 (13*o + 83 : 90*o + 25 : 1)
 (61*o + 62 : 19*o + 24 : 1)

julia> E = elliptic_curve(GF(101), [1, 2]);

julia> gens(E)
1-element Vector{EllipticCurvePoint{FqFieldElem}}:
 (27 : 57 : 1)
```
"""
function gens(E::EllipticCurve{T}) where {T <: FinFieldElem}
  return _grp_struct_with_gens(E)[2]
end

@doc raw"""
    abelian_group(E::EllipticCurve{<:FinFieldElem}) -> FinGenAbGroup, Map

Return an abelian group $A$ isomorphic to the group of rational points of $E$
and a map $E \to A$.

!!! warning
    The map is not implemented yet.

```jldoctest
julia> E = elliptic_curve(GF(101, 2), [1, 2]);

julia> A, _ = abelian_group(E);

julia> A
Z/2 x Z/5200
```
"""
function abelian_group(E::EllipticCurve{U}) where {U <: FinFieldElem}
  _invdiv, _gens = _grp_struct_with_gens(E)
  if length(_gens) == 0
    strct = ZZRingElem[]
    gens = elem_type(E)[]
  elseif length(_gens) == 1
    strct = copy(_invdiv)
    gens = _gens[1]
  elseif length(_gens) == 2
    P, Q = _gens
    # P generates a cyclic group of maximal order.
    # We change Q to Q - l*P, to make it not intersect
    # <P> (and still have the correct order)
    n1, n2 = _invdiv
    n = order(E)
    @assert Hecke._order_elem_via_fac(P) == n1
    @assert n2 == divexact(n, n1)
    _, k = ppio(n1, n2)
    Q = k * Q
    nQ = n2 * _order_elem_via_fac(n2 * Q) # could use that n2 * Q is killed by n1/k/n2
    S = divexact(n, nQ) * P
    T = n2 * Q
    x = disc_log(S, T, divexact(nQ, n2))
    Q = Q - x * divexact(n1, nQ) * P
    @assert _order_elem_via_fac(Q) == n2
    gens = Q, P
    strct = [n2, n1]
  end
  dlog = function(Q)
    error("Not implemented yet")
  end
  return abelian_group(strct), dlog
end

################################################################################
#
#  Discrete logarithm
#
################################################################################

# Just piggy back on the generic one

@doc raw"""
    disc_log(P::EllipticCurvePoint, Q::EllipticCurvePoint, [n::IntegerUnion]) -> ZZRingElem

Return the discrete logarithm $m$ of $Q$ with respect to the base $P$, that is,
$mP = Q$.

If a multiple $n$ of the order of $P$ is known, this can be supplied as an optional
argument.

```jldoctest
julia> E = elliptic_curve(GF(101), [1, 2]);

julia> P = E([6, 74])
(6 : 74 : 1)

julia> Q = E([85, 43])
(85 : 43 : 1)

julia> disc_log(P, Q)
13
```
"""
function disc_log(P::EllipticCurvePoint, Q::EllipticCurvePoint)
  @req parent(P) === parent(Q) "Points must lie on the same elliptic curve"
  n = _order_elem_via_fac(P)
  return disc_log(P, Q, n)
end

# n must be a multiple of the order of P
function disc_log(P::EllipticCurvePoint{T}, Q::EllipticCurvePoint{T}, n::IntegerUnion) where {T <: FinFieldElem}
  @req parent(P) === parent(Q) "Points must lie on the same elliptic curve"
  return disc_log_ph(P, Q, n, 1, (x, y) -> x + y, x -> -x, (x, n) -> n*x)
end
