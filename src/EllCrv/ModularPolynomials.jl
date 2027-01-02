const default_class_mod_pol_db = joinpath(artifact"ClassicalModularPolynomialsDB", "ClassicalModularPolynomialsDB", "data")

const _classical_modular_polynomial_cache = register_cache(Dict{Any, Any}())

@doc raw"""
    classical_modular_polynomial([R::MPolyRing,] n::Int) -> Poly

Return the classical modular polynomial of level $n$ in $\mathbf{Z}[x, y]$. If
a bivariate polynomial ring $R$ is supplied, return the polynomial in $R$ with
coefficients mapped to its base ring.

Levels $1 \le n \le 59$ are available from a database. For $n > 59$, only
prime levels are supported, using the isogeny volcano method of [BLS12](@cite);
an `ArgumentError` is raised where it finds no suitable order or needs primes
above `typemax(Int)`.
"""
classical_modular_polynomial

function classical_modular_polynomial(n::Int)
  return classical_modular_polynomial(Globals.Zxy, n)
end

function classical_modular_polynomial(R::MPolyRing, n::Int)
  @req nvars(R) == 2 "Polynomial ring must have two variables"
  @req n >= 1 "Level ($n) must be positive"
  @req n <= 59 || is_prime(n) "Classical modular polynomials of level above " *
                               "59 are only available for prime levels"
  get!(_classical_modular_polynomial_cache, (R, n)) do
    # a dynamic call, so that reading the database does not compile the
    # algorithm
    n > 59 && return Base.invokelatest(_classical_modular_polynomial_crt, R, n)
    open(joinpath(default_class_mod_pol_db, "$n")) do io
      b, exps = _parse(Vector{Vector{Int}}, io)
      @assert Char(b) == ','
      b, coeffs = _parse(Vector{ZZRingElem}, io)
      C = MPolyBuildCtx(R)
      for i in 1:length(exps)
        push_term!(C, base_ring(R)(coeffs[i]), exps[i])
        if exps[i][1] != exps[i][2]
          push_term!(C, base_ring(R)(coeffs[i]), reverse(exps[i]))
        end
      end
      return finish(C)
    end
  end::elem_type(R)
end

const default_atkin_mod_pol_db = joinpath(artifact"AtkinModularPolynomialsDB", "AtkinModularPolynomialsDB", "data")

const _atkin_modular_polynomial_cache = register_cache(Dict{Any, Any}())

@doc raw"""
    atkin_modular_polynomial([R::MPolyRing,] n::Int) -> Poly

Returns the Atkin modular polynomial of prime level $n as an element of
$\mathbf{Z}[x, y]$. If an optional bivariate polynomial $R$ is specified,
the polynomial will be evaluated at the variables of $R$.

Atkin modular polynomials are available up to level `400`.
"""
atkin_modular_polynomial

function atkin_modular_polynomial(n::Int)
  return atkin_modular_polynomial(Globals.Zxy, n)
end

function atkin_modular_polynomial(R::MPolyRing, n::Int)
  @req is_prime(n) "Level ($n) must be prime"
  @req 1 <= n <= 400 "Database only contains Atkin modular polynomials up to level 400"
  get!(_atkin_modular_polynomial_cache, (R, n)) do
    open(joinpath(default_atkin_mod_pol_db, "$n")) do io
      b, m = _parse(Int, io)
      @assert n == m
      @assert Char(b) == ','
      b, exps = _parse(Vector{Vector{Int}}, io)
      @assert Char(b) == ','
      b, coeffs = _parse(Vector{ZZRingElem}, io)
      C = MPolyBuildCtx(R)
      for i in 1:length(exps)
        push_term!(C, base_ring(R)(coeffs[i]), exps[i])
      end
      return finish(C)
    end
  end::elem_type(R)
end

################################################################################
#
#  Classical modular polynomials of prime level above the database
#
################################################################################

# References
#
# [BLS12] R. Broker, K. Lauter, A. V. Sutherland, "Modular polynomials via
#   isogeny volcanoes", Math. Comp. 81 (2012), 1201-1231.
# [BS10] R. Broker, A. V. Sutherland, "An explicit height bound for the
#   classical modular polynomial", Ramanujan J. 22 (2010), 293-313.
# [Sut11] A. V. Sutherland, "Computing Hilbert class polynomials with the
#   Chinese remainder theorem", Math. Comp. 80 (2011), 501-538.
# [BS07] D. J. Bernstein, J. P. Sorenson, "Modular exponentiation via the
#   explicit Chinese remainder theorem", Math. Comp. 76 (2007), 443-454.
# [Wat04] M. Watkins, "Class numbers of imaginary quadratic fields",
#   Math. Comp. 73 (2004), 907-938.
#
# Overview
#
# For a prime level ell > 59, Phi_ell is computed by Algorithm 6.1 of
# [BLS12]. An imaginary quadratic order O is chosen
# (_modular_polynomial_order), then a set of primes p
# (_modular_polynomial_crt_primes). For each p, Phi_ell mod p comes from
# isogeny volcanoes over F_p (Algorithm 2.1, _modular_polynomial_mod_p): from
# a root of a Hilbert class polynomial, the curves with endomorphism ring O
# (the surface) and those with endomorphism ring R = Z + ell O (the floor)
# are enumerated by the action of class groups; for ell + 2 curves j_i of the
# surface, Phi_ell(X, j_i) is the product of X - j over the ell + 1 curves j
# ell-isogenous to j_i, and Phi_ell mod p follows by interpolation in Y. The
# results for all p are combined by the Chinese remainder theorem (CRT), over
# Z or, by the explicit CRT, modulo m.
#
# Notation
#
# ell the level; O an order of discriminant D = u^2 d_K < -4, with d_K the
# discriminant of the maximal order O_K and u the conductor; R = Z + ell O,
# of discriminant ell^2 D; h(O) and cl(O) the class number and class group of
# O, and likewise for R and O_K, with classes represented by reduced binary
# quadratic forms; H_O the Hilbert class polynomial of O, whose roots mod p
# are the j-invariants of the surface; ell0 and ell1 the norms of the prime
# ideals whose classes generate the subgroups H of cl(O) and H_R of cl(R)
# that the walks enumerate; [L] the class of a prime above ell; kappa the
# exponents of a generator of the kernel of cl(R) -> cl(O); b the bound of
# [BLS12], Section 6.6, on h(O_K), on the primes of u and on ell1. The
# ell-volcano of a curve over F_p is its graph of ell-isogenies; its surface
# and floor are the curves with endomorphism ring O and R ([BLS12], Section
# 2; [Sut11], Section 4). cl(O) acts on the surface, a class sending a curve
# to the codomain of an isogeny whose kernel is cut out by an ideal of the
# class (the CM action, [BLS12], Section 5.3); the CM torsor of a subgroup is
# its orbit of a surface curve, and likewise for cl(R) on the floor. The
# floor curves ell-isogenous to a surface curve are its children; the
# children of one curve are siblings.
#
# Phi_ell is symmetric in X and Y, so its coefficients are kept as one
# vector, the coefficient vector: the coefficient of X^a Y^b, for
# 0 <= b <= a <= ell + 1, at the index _triangle_index(a, b); the others
# follow by symmetry. The explicit CRT computes c mod m from the residues of
# an integer c modulo primes whose product exceeds 4|c|, without computing c
# itself ([Sut11], Section 6).

# Phi_ell for a prime ell > 59 by Algorithm 6.1 of [BLS12]: Phi_ell modulo
# primes p from isogeny volcanoes over F_p (Algorithm 2.1), then the Chinese
# remainder theorem. The output is always correct; random choices affect the
# running time only.
function _classical_modular_polynomial_crt(R::MPolyRing, ell::Int)
  m = characteristic(base_ring(R))
  isone(m) && return zero(R)
  ord = _modular_polynomial_order(ell)
  ps = _modular_polynomial_crt_primes(ell, ord.D)
  # Section 6.2: the explicit CRT modulo m for small m, the coefficients over
  # Z for large m. Here the explicit CRT whenever m is at most the product of
  # the primes; for m = 0, and for m beyond it, the coefficients over Z are
  # computed once, in Zxy, and mapped.
  if iszero(m) || m > prod(ZZ(p) for (p, _) in ps)
    if R !== Globals.Zxy
      return _map_symmetric(R, classical_modular_polynomial(Globals.Zxy, ell))
    end
    c = _modular_polynomial_coefficients(ell, ord, ps)
    return _symmetric_from_triangle(R, ell, c)
  end
  c = _modular_polynomial_coefficients_mod(ell, ord, ps, m)
  return _symmetric_from_triangle(R, ell, c)
end

# The image in R of f in Zxy, coefficient by coefficient, as for the database.
function _map_symmetric(R::MPolyRing, f::ZZMPolyRingElem)
  C = MPolyBuildCtx(R)
  for (c, e) in zip(coefficients(f), exponent_vectors(f))
    push_term!(C, base_ring(R)(c), e)
  end
  return finish(C)
end

# The index of the coefficient of x^a y^b, a >= b, in the coefficient vector
# of a polynomial symmetric in x and y (Notation, above): the coefficients
# are listed by a, then b, the pairs (a, b) with b <= a forming a triangle.
_triangle_index(a::Int, b::Int) = div(a * (a + 1), 2) + b + 1

# Phi_ell in R from its coefficient vector c.

function _symmetric_from_triangle(R::MPolyRing, ell::Int, c::Vector{ZZRingElem})
  C = MPolyBuildCtx(R)
  for a in 0:(ell + 1), b in 0:a
    x = c[_triangle_index(a, b)]
    iszero(x) && continue
    push_term!(C, base_ring(R)(x), [a, b])
    a != b && push_term!(C, base_ring(R)(x), [b, a])
  end
  return finish(C)
end

# The class group of positive definite binary quadratic forms of discriminant
# d < 0, its elements the reduced forms: product, identity, inverse, power.
function _class_group_mul(f::QuadBin{ZZRingElem}, g::QuadBin{ZZRingElem})
  return reduction(compose(f, g))
end

function _class_group_one(d::ZZRingElem)
  b = mod(d, 2)
  return binary_quadratic_form(one(ZZ), b, divexact(b^2 - d, 4))
end

function _class_group_inv(f::QuadBin{ZZRingElem})
  return reduction(binary_quadratic_form(f[1], -f[2], f[3]))
end

function _class_group_pow(f::QuadBin{ZZRingElem}, n::Int)
  r = _class_group_one(discriminant(f))
  x = f
  # ends: n is halved at each step
  while n > 0
    isodd(n) && (r = _class_group_mul(r, x))
    n >>= 1
    n > 0 && (x = _class_group_mul(x, x))
  end
  return r
end

# Whether the class of f has order exactly N.
function _class_group_has_order(f::QuadBin{ZZRingElem}, N::Int)
  e = _class_group_one(discriminant(f))
  _class_group_pow(f, N) == e || return false
  return all(_class_group_pow(f, div(N, Int(q))) != e for (q, _) in factor(N))
end

# The k in [0, N) with [f]^k = [x], [f] of order N, by baby steps and giant
# steps; nothing if [x] is not a power of [f]. The m giant steps cover every
# k < m^2, and m^2 > N.
function _class_group_dlog(f::QuadBin{ZZRingElem}, x::QuadBin{ZZRingElem},
                           N::Int)
  m = isqrt(N) + 1
  baby = Dict{QuadBin{ZZRingElem}, Int}()
  y = _class_group_one(discriminant(f))
  for j in 0:(m - 1)
    get!(baby, y, j)
    y = _class_group_mul(y, f)
  end
  g = _class_group_inv(_class_group_pow(f, m))
  z = x
  for i in 0:(m - 1)
    j = get(baby, z, -1)
    j >= 0 && return mod(i * m + j, N)
    z = _class_group_mul(z, g)
  end
  return nothing
end

_prime_form_class(d::ZZRingElem, q::Int) = reduction(prime_form(d, ZZ(q)))

# The order of the class of f in the class group of its discriminant, of
# order N: from N, divided by each prime q of N while the power stays the
# identity, as _point_order_from_multiple does for points. Ends: at most the
# number of prime factors of N, with multiplicity, divisions.
function _class_group_order(f::QuadBin{ZZRingElem}, N::Int)
  e = _class_group_one(discriminant(f))
  n = N
  for (q, k) in factor(N)
    for _ in 1:k
      _class_group_pow(f, div(n, Int(q))) == e || break
      n = div(n, Int(q))
    end
  end
  return n
end

# A presentation, in the sense of [BLS12], Sections 5.1 and 6.6, of the
# subgroup H of the class group of discriminant d < -4, of order N, generated
# by prime forms: the class g0 of a prime form of norm ell0, of order n; and,
# if ell1 > 0, the class g1 of a prime form of norm ell1, a prime dividing d,
# when it is not a power of g0. As ell1 ramifies, g1 has order 2, so H is
# <g0> x <g1> of order 2n (split), or <g0> of order n (cyclic, g1 = nothing).
function _class_group_presentation(d::ZZRingElem, N::Int, ell0::Int,
                                   ell1::Int)
  g0 = _prime_form_class(d, ell0)
  n = _class_group_order(g0, N)
  ell1 == 0 && return (g0 = g0, n = n, g1 = nothing)
  g1 = _prime_form_class(d, ell1)
  @assert _class_group_mul(g1, g1) == _class_group_one(d)
  _class_group_dlog(g0, g1, n) === nothing || return (g0 = g0, n = n,
                                                     g1 = nothing)
  return (g0 = g0, n = n, g1 = g1)
end

# The order of the subgroup H of the presentation P.
_class_group_subgroup_order(P) = P.g1 === nothing ? P.n : 2 * P.n

# The exponents (x0, x1) with [x] = g0^x0 g1^x1 in the presentation P
# (x1 = 0 if P is cyclic), or nothing if [x] is not in its subgroup H.
function _class_group_exponents(P, x::QuadBin{ZZRingElem})
  k = _class_group_dlog(P.g0, x, P.n)
  k === nothing || return (k, 0)
  P.g1 === nothing && return nothing
  # x g1 = g0^k, so x = g0^k g1, as g1 = g1^-1
  k = _class_group_dlog(P.g0, _class_group_mul(x, P.g1), P.n)
  k === nothing && return nothing
  return (k, 1)
end

# x + s y for exponent vectors of the presentation P.
function _class_group_exponents_add(P, x::Tuple{Int, Int}, y::Tuple{Int, Int},
                                    s::Int = 1)
  return (mod(x[1] + s * y[1], P.n),
          P.g1 === nothing ? 0 : mod(x[2] + s * y[2], 2))
end

# A generator of the kernel of cl(R) -> cl(O), R = Z + ell O, O of
# discriminant D, ell split in O ([BLS12], Lemmas 3.1 and 3.2): the kernel is
# cyclic of order ell - 1, and its nontrivial elements are the classes of the
# invertible R-ideals ell S_i of norm ell^2, S_i = ell Z + (-b + sqrt(D))/2 Z,
# the forms (ell^2, ell b, (b^2 - D)/4) with b = D mod 2 and ell not dividing
# (b^2 - D)/4. One of them has order ell - 1; b runs over ell residues mod
# 2 ell, so the loop ends.
function _class_group_kernel_generator(D::ZZRingElem, ell::Int)
  for b in Int(mod(D, 2)):2:(2 * ell - 1)
    c = divexact(b^2 - D, 4)
    is_divisible_by(c, ell) && continue
    f = reduction(binary_quadratic_form(ZZ(ell)^2, ZZ(ell) * b, c))
    _class_group_has_order(f, ell - 1) && return f
  end
  error("no generator of the kernel found")
end

# The bound b of [BLS12], Section 6.6, on h(O_K), on the primes of the
# conductor u and on ell1: 59, so that every auxiliary Phi_q, q <= b, is in
# the database.
const _modular_polynomial_aux_bound = 59

# The largest |d_K| of an imaginary quadratic field of class number at most
# b = 59: 615883, of class number 57 ([Wat04], Table 4).
const _class_number_at_most_59_max_disc = 615883

# h[d] for every d <= N with -d = 1 mod 8 a fundamental discriminant: the
# number of reduced forms (a, b, c) of discriminant -d, |b| <= a <= c and
# b >= 0 if |b| = a or a = c, all primitive as -d is fundamental; b is odd
# as -d = 1 mod 8. Other entries are not class numbers.
function _class_numbers_1_mod_8(N::Int)
  h = zeros(Int32, N)
  for a in 1:isqrt(div(N, 3)), b in (-a + 1):a
    isodd(b) || continue
    for c in a:div(N + b^2, 4 * a)
      (c == a && b < 0) && continue
      d = 4 * a * c - b^2
      mod(d, 8) == 7 && (h[d] += 1)
    end
  end
  return h
end

# The order of [BLS12], Section 6.6, for an odd prime ell, with the small
# prime ell0 = 2 ("typically ell0 = 2") and the bound b = 59, so that every
# Phi_q used, q <= b, is in the database. The discriminant of O is
# D = u^2 d_K, with (1) d_K < -4 fundamental, (d_K/ell) = 1, h(d_K) <= b and
# u b-smooth, so that a root of H_O comes from one of H_{O_K}
# (_descend_to_order); here also (d_K/2) = 1 and u odd (2 splits in O, O is
# maximal at 2), and ell^2 |D| + 4 <= 4 typemax(Int), else no prime of the
# CRT fits an Int.
#
# Condition (2) of Section 6.6 asks that cl(O) and cl(R), R = Z + ell O, be
# generated by the class of an ideal of norm ell0, or by it and that of a
# ramified prime ell1 <= b. Algorithm 2.1 and the proof of Theorem 1 need
# less: ell + 2 distinct curves on the surface, each with its ell + 1
# ell-isogenous neighbours. So the walk enumerates only the subgroups those
# classes generate, which suffices when they contain every neighbour:
# - on the surface, the subgroup H of cl(O) has at least ell + 2 elements and
#   contains the class [L] of a prime above ell; the two surface neighbours
#   of the curve at x in H are those at x [L] and x [L]^-1, in H;
# - on the floor, the subgroup H_R of cl(R) generated by the same norms maps
#   into H, so it lies in the preimage of H under phi: cl(R) -> cl(O), which
#   has (ell - 1)|H| elements, as phi is onto with kernel of order ell - 1
#   ([BLS12], (3) and Lemma 3.2); if H_R has (ell - 1)|H| elements it is this
#   preimage, so it contains the kernel, and with every child of a curve of
#   the H-orbit all its siblings (a coset of the kernel).
# The conditions are tested by _modular_polynomial_order_presentation.
#
# Among the orders that qualify, the one of least h(O), then least |D|
# ("we also wish to minimize h(O) >= ell + 2"): the candidates are tested in
# that order and the first that qualifies is taken. Taking instead the order
# of least |H|, the group the walk enumerates, needs every candidate tested:
# measured on 2026-12-13 at ell = 61, 101, 211, 401 and 521, it found the same
# |H| or one up to 22% smaller (at 401), for a search of 2.6 to 58 s instead
# of 0.1 to 3.8 s. The candidates are those of
# _modular_polynomial_conductors for each d_K up to
# _class_number_at_most_59_max_disc, each tested once; if none qualifies, an
# ArgumentError.
function _modular_polynomial_order(ell::Int)
  b = _modular_polynomial_aux_bound
  dmax = div(4 * Int128(typemax(Int)) - 4, Int128(ell)^2)
  primes_u = [r for r in 3:b if is_prime(r) && r != ell]
  N = Int(min(_class_number_at_most_59_max_disc, dmax))
  hs = _class_numbers_1_mod_8(N)
  # (h(O), |D|, d, u)
  cands = Tuple{Int, Int, Int, Int}[]
  for d in 7:8:N
    (hs[d] <= b && is_fundamental_discriminant(-d) &&
     kronecker_symbol(-d, ell) == 1) || continue
    for (h, u) in _modular_polynomial_conductors(ell, d, Int(hs[d]), primes_u,
                                                 dmax)
      push!(cands, (h, u^2 * d, d, u))
    end
  end
  sort!(cands)
  for (h, _, d, u) in cands
    ord = _modular_polynomial_order_presentation(ell, -d, u, h)
    ord === nothing || return ord
  end
  throw(ArgumentError("The order search for level $ell exhausted its " *
                      "candidates" *
                      (N < _class_number_at_most_59_max_disc ?
                       " with |D| <= $N (primes up to typemax(Int))" : "")))
end

# The conductors u for d_K = -d with h(d_K) = h0 at which h(u^2 d_K) first
# reaches ell + 2, as (h(u^2 d_K), u): Section 6.6 takes the u "for which
# h(u^2 d_K) is slightly greater than ell + 2". u is built from the primes in
# primes_u in increasing order, each u once, by
# h(u^2 d_K) = h0 u prod_{r | u} (1 - (d_K/r)/r) ([BLS12], (5)), and is not
# extended once h(u^2 d_K) >= ell + 2 (h only grows with u). Ends: u grows by
# a factor r >= 3 at each step, and u^2 d <= dmax.
function _modular_polynomial_conductors(ell::Int, d::Int, h0::Int,
                                        primes_u::Vector{Int}, dmax::Int128)
  res = Tuple{Int, Int}[]
  stack = [(1, h0, 1)]
  while !isempty(stack)
    u, h, i = pop!(stack)
    if h >= ell + 2
      push!(res, (h, u))
      continue
    end
    for k in i:length(primes_u)
      r = primes_u[k]
      Int128(u * r)^2 * d <= dmax || break
      hh = h * (is_divisible_by(u, r) ? r : r - kronecker_symbol(-d, r))
      push!(stack, (u * r, hh, k))
    end
  end
  return res
end

# The data of _modular_polynomial_order for the candidate D0 = d_K, u, h, or
# nothing: ell1 = 0 (no second generator) or a prime ell1 <= b dividing D0,
# not dividing u ell (ramified in O; 6.6: "two ideals with norms ell0 and
# ell1, where ell1 <= b is ramified"), tried in this order, the first for
# which the subgroups H of cl(O) and H_R of cl(R) meet the conditions of
# _modular_polynomial_order; their presentations PO and PR; e, the exponents
# of [L] in PO; kappa, those of a generator of the kernel of cl(R) -> cl(O)
# in PR.
function _modular_polynomial_order_presentation(ell::Int, D0::Int, u::Int,
                                                h::Int)
  D = ZZ(u)^2 * D0
  dR = ZZ(ell)^2 * D
  # h(R) = (ell - 1) h, as ell splits and O* = R* = {1, -1}
  hR = (ell - 1) * h
  # ell0 = 2 ("typically ell0 = 2"); the 2-isogeny walk of _isogeny_cycle,
  # u odd and d_K = 1 mod 8 rely on it
  ell0 = 2
  ram = [q for q in 3:_modular_polynomial_aux_bound
         if is_prime(q) && q != ell && is_divisible_by(D0, q) &&
            !is_divisible_by(u, q)]
  for ell1 in (0, ram...)
    PO = _class_group_presentation(D, h, ell0, ell1)
    s = _class_group_subgroup_order(PO)
    s >= ell + 2 || continue
    e = _class_group_exponents(PO, _prime_form_class(D, ell))
    e === nothing && continue
    PR = _class_group_presentation(dR, hR, ell0, ell1)
    _class_group_subgroup_order(PR) == (ell - 1) * s || continue
    kappa = _class_group_exponents(PR, _class_group_kernel_generator(D, ell))
    @assert kappa !== nothing
    return (D = Int(D), D0 = D0, u = u, h = h, ell1 = ell1, PO = PO, PR = PR,
            e = e, kappa = kappa)
  end
  return nothing
end

# The height bound of [BS10] for Phi_ell, the smaller of Corollary 9 and
# Theorem 1: log |c| <= B for every coefficient c (natural log), as a ball.
function _modular_polynomial_height_bound(ell::Int)
  x = ArbField(64)(ell)
  return 6 * x * log(x) + min(18 * x, 16 * x + 14 * sqrt(x) * log(x))
end

# The CRT primes of [BLS12], (12): p = (t^2 - v^2 ell^2 D)/4 with
# t = 2 mod ell, v >= 1 and ell not dividing v, which split completely in the
# ray class field of conductor ell of O and not in the ring class field of
# Z + ell^2 O (Theorem 4.1). Also gcd(v, D) = 1, so that ell1 and the primes
# q | u, which divide D, do not divide v: the ell1-volcanoes have depth 0
# (Section 4.3) and the q-volcanoes depth v_q(u) (_descend_to_order); v is
# even, as D = 1 mod 8, and not divisible by 4, so that the 2-volcanoes have
# depth 1; ell^3 does not divide p + 1 - t, so that the ell-Sylow subgroup of
# the curves of Algorithm 2.1 is E[ell]. Section 6.1 fixes v ("If D = 1 mod 8,
# fix v = 2 ... for increasing t = 2 mod ell"), but "we cannot guarantee we will
# find any primes with a fixed value of v"; so t and v both vary, as in
# Algorithm 6.2, and such primes have positive density (Theorem 4.4). The
# smallest are taken, until the sum of their logarithms exceeds B + 2 log 2,
# B the height bound (Algorithm 6.2, Step 3d), so that their product exceeds
# 4 exp(B), as the explicit CRT needs (Section 6.2). The bound Y on p doubles
# up to typemax(Int), so the loop ends; beyond it, an ArgumentError.
function _modular_polynomial_crt_primes(ell::Int, D::Int)
  B = _modular_polynomial_height_bound(ell)
  R = parent(B)
  target = B + log(R(4))
  W = Int128(typemax(Int))
  Y = max(div(Int128(ell)^2 * abs(D), 4), Int128(1))
  # ends: Y doubles until it reaches W
  while true
    Y = min(Y, W)
    ps = _modular_polynomial_crt_primes_upto(ell, D, Y)
    s = zero(R)
    for k in eachindex(ps)
      s += log(R(ps[k][1]))
      # true only if it holds for every point of the two balls
      s > target && return ps[1:k]
    end
    @req Y < W "Level $ell needs CRT primes above typemax(Int)"
    Y = 2 * Y
  end
end

# The primes of _modular_polynomial_crt_primes up to Y, with their traces t,
# in increasing order. v runs while v^2 ell^2 |D| <= 4Y and t over the
# residues 2 mod ell with t^2 <= 4Y, so both loops are finite.
function _modular_polynomial_crt_primes_upto(ell::Int, D::Int, Y::Int128)
  w = Int128(ell)^2 * abs(D)
  ps = Tuple{Int, Int}[]
  v = 0
  while true
    v += 1
    r = 4 * Y - Int128(v)^2 * w
    r < 0 && break
    (is_divisible_by(v, ell) || is_divisible_by(v, 4) ||
     !isone(gcd(ZZ(v), ZZ(D)))) && continue
    tmax = isqrt(r)
    # t = 2 + k ell with |t| <= tmax
    for k in -div(tmax + 2, ell):div(tmax - 2, ell)
      t = 2 + k * ell
      abs(t) <= tmax || continue
      q4 = Int128(t)^2 + Int128(v)^2 * w
      iszero(mod(q4, 4)) || continue
      p = Int(div(q4, 4))
      is_prime(p) || continue
      is_divisible_by(ZZ(p) + 1 - t, ZZ(ell)^3) && continue
      push!(ps, (p, t))
    end
  end
  sort!(ps)
  # the trace t = 2 mod ell fixes the Frobenius up to conjugation, so a prime
  # comes from one pair (t, v) only
  @assert allunique(first.(ps))
  return ps
end

# Phi_ell(X, Y) as the table of its coefficients, the entry [a + 1, b + 1] that
# of X^a Y^b, for a prime ell.
function _modular_polynomial_table(ell::Int)
  phi = classical_modular_polynomial(ell)
  T = zero_matrix(ZZ, ell + 2, ell + 2)
  for (c, e) in zip(coefficients(phi), exponent_vectors(phi))
    T[e[1] + 1, e[2] + 1] = c
  end
  return T
end

# Phi(X, j) in Fx, T the table of Phi over F_p: the table times the vector of
# powers of j, by FLINT.
function _modular_polynomial_at(Fx::fpPolyRing, T::fpMatrix, j::fpFieldElem)
  pw = Vector{UInt}(undef, ncols(T))
  x = one(j)
  for b in eachindex(pw)
    pw[b] = data(x)
    x *= j
  end
  return Fx(mul!(Vector{UInt}(undef, nrows(T)), T, pw))
end

# The table of Phi_ell over the finite field F, for a prime ell. For
# ell <= 59 it comes from the database; above, from
# classical_modular_polynomial modulo the characteristic. That polynomial is
# computed over the prime field, whose polynomial ring is cached, so it is
# computed once for each characteristic.
function _modular_polynomial_table(F::FinField, ell::Int)
  if ell <= 59
    return matrix(F, _modular_polynomial_table(ell))
  end
  R, _ = polynomial_ring(GF(characteristic(F)), [:x, :y])
  phi = classical_modular_polynomial(R, ell)
  T = zero_matrix(F, ell + 2, ell + 2)
  for (c, e) in zip(coefficients(phi), exponent_vectors(phi))
    T[e[1] + 1, e[2] + 1] = F(lift(ZZ, c))
  end
  return T
end

# Phi(X, j) in Fx, where T is the table of Phi over the field of j, for any
# finite field. Computed by Horner's rule in Y.
function _modular_polynomial_at(Fx::PolyRing{E}, T::MatElem{E},
                                j::E) where {E <: FinFieldElem}
  n = ncols(T)
  cs = [T[a, n] for a in 1:nrows(T)]
  for b in (n - 1):-1:1, a in eachindex(cs)
    cs[a] = cs[a] * j + T[a, b]
  end
  return Fx(cs)
end

# The n j-invariants j_0, j_1, ... of the 2-isogeny cycle from j0 on the
# surface of its 2-volcano of depth 1 ([Sut11], Section 4.2, WalkSurfacePath
# with d = 1); j_1 is second if given (one of the two surface neighbours of
# j0), else either. A surface vertex j_k has three neighbours: j_{k-1},
# j_{k+1} and one on the floor, which has no neighbour but j_k. So of the two
# steps from j_k that do not go back (_next_2_isogeny_step, the quadratic
# formula), j_{k+1} is the one from which a path goes on, and the steps from
# it are the next candidates.
function _isogeny_cycle(Fx::fpPolyRing, j0, n::Int; second = nothing)
  if second === nothing
    # the first step, once per cycle: a surface root of Phi_2(j0, X)
    a, b, c = _modular_polynomial_2(j0)
    X = gen(Fx)
    second = first(r for r in roots(X^3 + a * X^2 + b * X + c)
                   if _next_2_isogeny_step(r, j0) !== nothing)
  end
  J = [j0, second]
  next = _next_2_isogeny_step(second, j0)
  # ends: one j-invariant more at each step
  while length(J) < n
    c1, c2 = next
    c = c1
    next = _next_2_isogeny_step(c1, J[end])
    if next === nothing
      c = c2
      next = _next_2_isogeny_step(c2, J[end])
    end
    push!(J, c)
  end
  return J
end

# The codomain of the ell-isogeny with kernel generated by the point P of order
# ell on y^2 = x^3 + A x + B: Velu's formulas as in Algorithm 6.4 of [BLS12].
function _velu_codomain(A, B, P, ell::Int)
  t = zero(A)
  w = zero(A)
  Q = set!(infinity(parent(P)), P)
  for _ in 1:div(ell - 1, 2)
    s = 6 * Q[1]^2 + 2 * A
    t += s
    w += 4 * Q[2]^2 + s * Q[1]
    add!(Q, Q, P)
  end
  return A - 5 * t, B - 7 * w
end

_short_weierstrass_j_invariant(A, B) = 6912 * A^3 // (4 * A^3 + 27 * B^2)

# Step 4 of Algorithm 2.1: a child of the surface curve j, an ell-isogenous
# curve with endomorphism ring R, that is, whose j-invariant is not on the
# surface. The curve
# y^2 = x^3 + 3k x + 2k with k = j/(1728 - j) has j-invariant j; it or its
# quadratic twist by the non-square c has trace t, and Section 6.3 tells
# which by generating a point of order ell: on the curve of trace t the
# ell-Sylow subgroup is E[ell] (Theorem 4.1; ell^3 does not divide
# N = p + 1 - t), so P = (N/ell^2) Q is a uniform point of E[ell] (Section 6.3
# prints the multiplier (p + 1 - t)/ell instead; it kills E[ell], so P would
# always be 0), while the twist has p + 1 + t = 4 mod ell points and no point
# of order ell.
function _floor_isogenous_j_invariant(F, j, p::Int, t::Int, ell::Int, c,
                                      surface)
  k = j // (1728 - j)
  A, B = 3 * k, 2 * k
  E = elliptic_curve(F, [A, B])
  n = Int(divexact(ZZ(p) + 1 - t, ell^2))
  # ends with probability 1: on the curve of trace t, P != 0 with probability
  # 1 - 1/ell^2, and at most 2 of the ell + 1 subgroups of order ell lead to the
  # surface (Section 6.3); on the twist, a P != 0 has ell P != 0, so the twist
  # is left at the first such P
  while true
    P = n * rand(E)
    is_infinite(P) && continue
    if !is_infinite(ell * P)
      A, B = A * c^2, B * c^3
      E = elliptic_curve(F, [A, B])
      continue
    end
    jc = _short_weierstrass_j_invariant(_velu_codomain(A, B, P, ell)...)
    haskey(surface, jc) || return jc
  end
end

# The CM torsor of a class group with presentation P ([BLS12], Sections 5.3
# and 6.6) from j0: the j-invariants j0 g0^x0 g1^x1 as C[x1 + 1][x0 + 1],
# 0 <= x0 < P.n, by 2-isogeny cycles. If P is split, the second cycle starts
# at the only root of Phi_{ell1}(X, j0) in F_p (T1; ell1 ramified and its
# volcano of depth 0) and is oriented as the first by the only root of
# Phi_{ell1}(X, C[1][2]), a 2-neighbour of that start: one extra
# ell1-isogeny, as in Section 6.6.
function _cm_torsor(Fx::fpPolyRing, T1, j0, P)
  C = [_isogeny_cycle(Fx, j0, P.n)]
  P.g1 === nothing && return C
  a = _only_root(_modular_polynomial_at(Fx, T1, j0))
  b = _only_root(_modular_polynomial_at(Fx, T1, C[1][2]))
  push!(C, _isogeny_cycle(Fx, a, P.n; second = b))
  return C
end

function _only_root(f::PolyRingElem)
  r = roots(f)
  @assert length(r) == 1
  return r[1]
end

# A j-invariant with endomorphism ring O from a root j of H_{O_K} in F_p, as
# condition (1) of [BLS12], Section 6.6 allows: for each prime q | u, the
# floor of the q-volcano of j, whose depth is v_q(u), as the conductor of
# Z[pi], pi the Frobenius endomorphism, is u ell v and q divides neither ell
# nor v. A walk in a q-volcano
# changes only the q-part of the conductor of the endomorphism ring ([Sut11],
# Proposition 2), so H_O itself is never needed.
function _descend_to_order(Fx::fpPolyRing, T::Dict{Int, fpMatrix},
                           j::fpFieldElem, u::Int)
  for (q, d) in factor(u)
    j = _volcano_floor(Fx, T[q], j, d)
  end
  return j
end

# A vertex on the floor of the q-volcano of depth d >= 1 of j, from j on its
# surface ([Sut11], Section 4.1, Algorithm Descend). A path that never steps
# back and has left the surface goes down at every step, so it reaches the
# floor, where a vertex has no neighbour but its parent, after d steps; a
# path that starts along the surface does not. At most two neighbours of j
# lie on the surface, so one of the first three gives the floor.
function _volcano_floor(Fx::fpPolyRing, T::fpMatrix, j::fpFieldElem, d::Int)
  X = gen(Fx)
  cofactor(c, prev) = divexact(_modular_polynomial_at(Fx, T, c), X - prev)
  for c in Iterators.take(roots(_modular_polynomial_at(Fx, T, j)), 3)
    prev, cur = j, c
    for _ in 2:d
      prev, cur = cur, first(roots(cofactor(cur, prev)))
    end
    isempty(roots(cofactor(cur, prev))) && return cur
  end
  error("no path to the floor of the volcano")
end

# The polynomials in Y of degree below n = length(nodes) through the points
# (nodes[i], A[i, k]), one for each column k of A, as the columns of the
# result (constant term first): Step 7 of Algorithm 2.1 of [BLS12], by fast
# interpolation on the product tree of the nodes, as in its Section 6.5, by
# FLINT. The tree and the interpolation weights depend only on the nodes, so
# they are built once for all columns.
function _interpolate_columns(F::fpField, nodes::Vector{fpFieldElem},
                              A::Matrix{UInt})
  n = length(nodes)
  @assert size(A, 1) == n
  m = Nemo.nmod_t(F)
  xs = UInt[data(x) for x in nodes]
  w = Vector{UInt}(undef, n)
  C = similar(A)
  tree = @ccall libflint._nmod_poly_tree_alloc(n::Int)::Ptr{Ptr{UInt}}
  try
    GC.@preserve xs w A C begin
      @ccall libflint._nmod_poly_tree_build(tree::Ptr{Ptr{UInt}},
        pointer(xs)::Ptr{UInt}, n::Int, m::Nemo.nmod_t)::Nothing
      @ccall libflint._nmod_poly_interpolation_weights(pointer(w)::Ptr{UInt},
        tree::Ptr{Ptr{UInt}}, n::Int, m::Nemo.nmod_t)::Nothing
      for k in axes(A, 2)
        o = (k - 1) * n + 1
        @ccall libflint._nmod_poly_interpolate_nmod_vec_fast_precomp(
          pointer(C, o)::Ptr{UInt}, pointer(A, o)::Ptr{UInt},
          tree::Ptr{Ptr{UInt}}, pointer(w)::Ptr{UInt}, n::Int,
          m::Nemo.nmod_t)::Nothing
      end
    end
  finally
    @ccall libflint._nmod_poly_tree_free(tree::Ptr{Ptr{UInt}}, n::Int)::Nothing
  end
  return C
end

# Algorithm 2.1 of [BLS12]: the coefficient vector of Phi_ell mod p, for a
# prime p of _modular_polynomial_crt_primes with trace t. The surface curves
# walked are the orbit of one of them under the subgroup H of cl(O) of
# _modular_polynomial_order (the CM torsor of H), each kept with the
# exponents x of its class in the presentation PO; the two ell-neighbours of
# the curve at x on the surface are the curves at x + e and x - e. The floor
# curves walked are the orbit of a child of the first surface curve under
# H_R, each kept with its exponents y in PR; the ell - 1 children of a
# surface curve are the curves at the coset y + <kappa> of one of them, y,
# as they are a coset of the kernel of cl(R) -> cl(O) (Lemmas 3.1 and 3.2),
# which lies in H_R. For ell + 2 surface curves j, Phi_ell(X, j) is the
# product of X - j' over these ell + 1 neighbours j'; then interpolation in
# Y.
function _modular_polynomial_mod_p(ell::Int, ord, HK::ZZPolyRingElem,
                    tables::Dict{Int, ZZMatrix}, p::Int, t::Int)
  F = Native.GF(p; cached = false)
  Fx, X = polynomial_ring(F, :X; cached = false)
  T = Dict(q => change_base_ring(F, M) for (q, M) in tables)
  T1 = ord.ell1 == 0 ? nothing : T[ord.ell1]
  PO, PR = ord.PO, ord.PR
  at(C, x) = C[x[2] + 1][x[1] + 1]
  points(P, C) = Iterators.product(0:(P.n - 1), 0:(length(C) - 1))
  c = F(2)
  # ends: p is odd, so F_p has a non-square
  while is_square(c)
    c += 1
  end
  jK = first(roots(map_coefficients(F, HK; parent = Fx)))
  J = _cm_torsor(Fx, T1, _descend_to_order(Fx, T, jK, ord.u), PO)
  surface = Dict(at(J, x) => x for x in points(PO, J))
  sH = _class_group_subgroup_order(PO)
  @assert length(surface) == sH
  nodes = [at(J, x) for x in points(PO, J)][1:(ell + 2)]
  children = [_floor_isogenous_j_invariant(F, j, p, t, ell, c, surface)
              for j in nodes]
  JR = _cm_torsor(Fx, T1, children[1], PR)
  floor = Dict(at(JR, y) => y for y in points(PR, JR))
  @assert length(floor) == (ell - 1) * sH
  A = Matrix{UInt}(undef, ell + 2, ell + 2)
  for i in 1:(ell + 2)
    x = surface[nodes[i]]
    nbrs = [at(J, _class_group_exponents_add(PO, x, ord.e, 1)),
            at(J, _class_group_exponents_add(PO, x, ord.e, -1))]
    y = floor[children[i]]
    append!(nbrs, at(JR, _class_group_exponents_add(PR, y, ord.kappa, s))
                  for s in 0:(ell - 2))
    f = from_roots(Fx, nbrs)
    for a in 0:(ell + 1)
      A[i, a + 1] = data(coeff(f, a))
    end
  end
  # B[b + 1, a + 1] is the coefficient of X^a Y^b
  B = _interpolate_columns(F, nodes, A)
  res = Vector{Int}(undef, _triangle_index(ell + 1, ell + 1))
  for a in 0:(ell + 1), b in 0:a
    res[_triangle_index(a, b)] = Int(B[b + 1, a + 1])
  end
  return res
end

# The data that every prime needs: H_{O_K} over Z (Nemo's, of degree
# h(d_K) <= 59; Step 1 of Algorithm 6.1 with Section 6.6) and the coefficient
# tables of Phi_{ell1} and of Phi_q for the primes q | u.
function _modular_polynomial_crt_setup(ord)
  Zx, _ = polynomial_ring(ZZ, :x; cached = false)
  HK = hilbert_class_polynomial(ord.D0, Zx)
  qs = [ord.ell1 == 0 ? Int[] : [ord.ell1]; [q for (q, _) in factor(ord.u)]]
  return HK, Dict(q => _modular_polynomial_table(q) for q in qs)
end

# The coefficient vector of Phi_ell over Z: the residues modulo every prime,
# then the CRT with symmetric residues, the product of the primes exceeding
# twice every coefficient ([BLS12], Section 6.2).
function _modular_polynomial_coefficients(ell::Int, ord,
                                          ps::Vector{Tuple{Int, Int}})
  HK, tables = _modular_polynomial_crt_setup(ord)
  n = _triangle_index(ell + 1, ell + 1)
  res = Matrix{Int}(undef, n, length(ps))
  for (i, (p, t)) in enumerate(ps)
    res[:, i] = _modular_polynomial_mod_p(ell, ord, HK, tables, p, t)
  end
  env = crt_env(ZZRingElem[ZZ(p) for (p, _) in ps])
  b = ZZRingElem[ZZ() for _ in ps]
  c = Vector{ZZRingElem}(undef, n)
  for k in 1:n
    for i in eachindex(ps)
      set!(b[i], res[k, i])
    end
    c[k] = crt_signed(b, env)
  end
  return c
end

# The coefficient vector of Phi_ell mod m by the explicit CRT ([BLS12],
# Section 6.2): the product of the primes exceeds 4|c| for every coefficient c.
function _modular_polynomial_coefficients_mod(ell::Int, ord,
                                              ps::Vector{Tuple{Int, Int}},
                                              m::ZZRingElem)
  HK, tables = _modular_polynomial_crt_setup(ord)
  n = _triangle_index(ell + 1, ell + 1)
  return _explicit_crt(first.(ps), m, n) do i
    p, t = ps[i]
    return _modular_polynomial_mod_p(ell, ord, HK, tables, p, t)
  end
end

# The explicit CRT ([Sut11], Section 6.2, Algorithms 2.3 to 2.5): the residues
# in [0, m) of n integers c, given by their residues modulo distinct primes
# p_i. residues(i) returns the vector of the n residues in [0, p_i) modulo
# p_i = ps[i]; it is called once for each i, in order, and its result is not
# kept, so the memory is that of n integers modulo m.
#
# The product M of the primes must exceed 4|c|. Then, with M_i = M/p_i,
# a_i = 1/M_i mod p_i and d_i = c a_i mod p_i, c = sum_i d_i M_i - r M, where r
# is the integer closest to sum_i d_i/p_i ([BS07], Theorem 3.1), and
#   r = floor(3/4 + 2^-delta s),   s = sum_i floor(2^delta d_i/p_i),
# for 2^delta >= 2k, k the number of primes ([BS07], Theorem 2.2). Here
# delta = ceil(log2(k)) + 2 ([Sut11], Section 6.2), so 2^delta >= 4k. For
# k < 2^30, 2^delta <= 2^32 and s < 2^delta k < 2^62, which fits in an Int64.
function _explicit_crt(residues, ps::Vector{Int}, m::ZZRingElem, n::Int)
  k = length(ps)
  @assert 0 < k < 2^30
  delta = clog(ZZ(k), 2) + 2
  M = prod(ZZ, ps)
  C = ZZRingElem[ZZ() for _ in 1:n]
  s = zeros(Int64, n)
  for (i, p) in enumerate(ps)
    Mi = divexact(M, p)
    ai = Int(invmod(mod(Mi, p), ZZ(p)))
    mod!(Mi, m)
    c = residues(i)
    for j in 1:n
      d = mod(widemul(c[j], ai), p)
      addmul!(C[j], Mi, Int(d))
      mod!(C[j], m)
      s[j] += Int64(div(d << delta, p))
    end
  end
  Mm = mod(M, m)
  # floor(3/4 + 2^-delta s), as delta >= 2
  offset = Int64(3) << (delta - 2)
  return ZZRingElem[mod(C[j] - ((s[j] + offset) >> delta) * Mm, m)
                    for j in 1:n]
end
