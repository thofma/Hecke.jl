################################################################################
#
#  The discriminant of the endomorphism ring of an elliptic curve
#
################################################################################

# References
#
# [BS11] G. Bisson, A. V. Sutherland, "Computing the endomorphism ring of an
#   ordinary elliptic curve over a finite field", J. Number Theory 131
#   (2011), 815-831.
# [CS24] J. E. Cremona, A. V. Sutherland, "Computing the endomorphism ring of
#   an elliptic curve over a number field", Contemp. Math. 796 (2024),
#   75-102.
# [Cox22] D. A. Cox, "Primes of the form x^2 + ny^2", third edition, 2022.
# [Koh96] D. Kohel, "Endomorphism rings of elliptic curves over finite
#   fields", PhD thesis, University of California, Berkeley, 1996.
# [Sut11] A. V. Sutherland, "Computing Hilbert class polynomials with the
#   Chinese remainder theorem", Math. Comp. 80 (2011), 501-538.
#
# Overview
#
# Finite fields. Let E be an ordinary curve over F_q with trace t, and write
# t^2 - 4q = v^2 d_K with d_K a fundamental discriminant. Then End(E) is the
# order of conductor u in Q(sqrt(d_K)) for some divisor u of v ([BS11], (1)
# and (2)), and the result is u^2 d_K. Algorithm 1 of [BS11] finds, for each
# prime p of v, the power of p in u:
#
# - for small p, as the level of j(E) on its p-volcano, the graph of
#   p-isogenies ([Sut11], Section 4.1);
# - for large p, with a relation: a product of classes of prime forms that is
#   trivial in one class group and not in another. Walking the isogenies of
#   the relation from j(E) tells which holds in the class group of End(E)
#   ([BS11], Corollary 4).
#
# Relations are found by FindRelation ([BS11], Section 3.4), from random
# products of prime forms, or, when the class groups are too small for it,
# as in the proof of [BS11], Proposition 5.
#
# Number fields. Algorithm 2 of [CS24] decides whether the minimal polynomial
# H of j(E) is a Hilbert class polynomial H_D, and if so finds D. It looks for
# a prime p at which H has a root j_p in F_p that is the j-invariant of an
# ordinary curve. The discriminant of that curve's endomorphism ring is D,
# and its conductor is determined by the class number h = deg(H) ([CS24],
# Remark 33). The answer is confirmed by computing H_D.
#
# Notation
#
# d_K, v, u: as above.
# w: a multiple of u that divides v; the algorithm reduces it to u.
# Relation R: a list of pairs (ell_i, e_i) with e_i > 0 and each ell_i a
#   prime that does not divide v*q and splits in Q(sqrt(d_K)), that is,
#   (d_K | ell_i) = 1 ([BS11], Section 2.3).
# #R/D: the number of signs tau = (tau_i) with prod alpha_i^(tau_i e_i) = 1
#   in the class group cl(D), where alpha_i is the class of a prime form of
#   norm ell_i ([BS11], (3)).
# L(x) = exp(sqrt(log x log log x)).

@doc raw"""
    cm_discriminant(E::EllipticCurve) -> ZZRingElem

Return the discriminant of the endomorphism ring of $E$ over an algebraic
closure of its base field, an imaginary quadratic order.

If $E$ is defined over a finite field, it must be ordinary; an
`ArgumentError` is raised if $E$ is supersingular. The discriminant is
computed by Algorithm 1 of [BS11](@cite).

If $E$ is defined over the rationals or a number field, an `ArgumentError`
is raised if $E$ has no complex multiplication. The discriminant $D$ is
computed by Algorithm 2 of
[Cremona and Sutherland](https://doi.org/10.1090/conm/796/15998).

# Examples

```jldoctest
julia> E = elliptic_curve_from_j_invariant(GF(107)(19));

julia> cm_discriminant(E)
-71

julia> cm_discriminant(elliptic_curve_from_j_invariant(QQ(54000)))
-12
```
"""
function cm_discriminant(E::EllipticCurve{<:FinFieldElem})
  return _cm_discriminant(E)
end

function cm_discriminant(E::EllipticCurve{<:Union{QQFieldElem, NumFieldElem}})
  return _cm_discriminant(E)
end

################################################################################
#
#  Over a finite field: [BS11], Algorithm 1
#
################################################################################

# L(x) = exp(sqrt(log x log log x)), defined for x > e ([BS11], Section 1).
function _subexponential(x::Union{ZZRingElem, Real})
  lx = Float64(log(x))
  return exp(sqrt(lx * log(lx)))
end

# Whether j is 0 or 1728. These are the only j-invariants of curves with
# automorphisms other than 1 and -1.
_has_extra_automorphisms(j::FieldElem) = is_zero(j) || j == 1728

# The keyword arguments are the choices that [BS11] leaves open:
#
# - volcano_bound: the bound B of Algorithm 1, step 2 ("Select a bound B"),
#   called b_climb below. nothing means the larger of the value of
#   Corollary 7 and 59, the largest level of the database of classical
#   modular polynomials, so that every prime whose Phi_p is precomputed is
#   handled by its volcano, as in the example of [BS11], Section 5.1. In
#   timings over F_p for p from 2^24 to 2^56 this was never slower than the
#   value of Corollary 7 alone, and 30 to 1300 times faster when v has a
#   prime between the two.
# - smoothness_exponent (mu), max_nonzero_exponents (k0),
#   exponent_bound_power (omega): the parameters of FindRelation (Section
#   3.4), with the values [BS11] uses.
# - smoothness_bound_growth (r): the factor by which FindRelation raises its
#   smoothness bound after each round; [BS11] asks for a constant "slightly
#   greater than 1" and gives no value. A larger factor needs fewer rounds
#   but lets larger primes into the relations, whose modular polynomials
#   are costly. In timings over F_p for p from 2^32 to 2^56, 1.5 had the
#   lowest total of 1.1, 1.2, 1.3, 1.5 and 2 (first or second at each
#   size) and the smallest slowest calls at 2^48 and 2^56.
# - max_rounds: the number of rounds after which FindRelation gives up;
#   [BS11] gives no bound. With r = 1.5, none of about 1550 searches over
#   F_p for p from 2^24 to 2^56 needed more than 8 rounds. Of the searches
#   at 2^40 still running after the median round, a fraction 0.11 needed
#   another (at most 0.19 at 95% confidence); taking 0.19 for every later
#   round, 18 rounds are exceeded with probability below 10^-9. The bound
#   reaches B r^(max_rounds - 1), so the limit also bounds the primes a
#   relation can contain.
function _cm_discriminant(E::EllipticCurve{<:FinFieldElem};
                          volcano_bound::Union{Nothing, Real} = nothing,
                          smoothness_exponent::Real = 1 / sqrt(6),
                          max_nonzero_exponents::Int = 3,
                          exponent_bound_power::Real = 1.6,
                          smoothness_bound_growth::Real = 1.5,
                          max_rounds::Int = 18,
                          rng::AbstractRNG = Random.default_rng())
  @req volcano_bound === nothing || volcano_bound >= 3 "The volcano bound " *
    "must be at least 3"
  @req smoothness_exponent > 0 "The smoothness exponent must be positive"
  @req max_nonzero_exponents > 0 "The number of nonzero exponents must be " *
    "positive"
  @req exponent_bound_power > 1 "The exponent bound power must be above 1"
  @req smoothness_bound_growth > 1 "The smoothness bound growth must be " *
    "above 1"
  @req max_rounds > 0 "The number of rounds must be positive"
  # Checked first: it is cheap, and point counting is the costliest step.
  @req !is_supersingular(E) "E must be ordinary"
  j = j_invariant(E)
  # End(E) contains Z[zeta_3] or Z[i], which are maximal orders.
  is_zero(j) && return ZZ(-3)
  j == 1728 && return ZZ(-4)
  K = base_field(E)
  q = order(K)
  t = trace_of_frobenius(E)
  d_pi = t^2 - 4 * q
  d_K = fundamental_discriminant(d_pi)
  v = isqrt(divexact(d_pi, d_K))
  isone(v) && return d_K
  # Here q > 2, since over F_2 every ordinary curve has t = 1 or -1, so
  # t^2 - 8 = -7 and v = 1, and L(q) is defined. The bound is at least 3:
  # Proposition 5, which guarantees a relation for every prime above the
  # bound, holds only for primes above 3.
  b_climb = volcano_bound === nothing ?
            max(59.0, _subexponential(q)^(1 / sqrt(12))) :
            Float64(volcano_bound)
  # An integer is at most b_climb exactly when it is at most its floor.
  b_climb = ZZ(floor(BigInt, b_climb))
  Fx, _ = polynomial_ring(K, :X; cached = false)
  tables = Dict{Int, dense_matrix_type(K)}()
  w = v
  # Ends: one step for each prime factor of v.
  for (p, d) in sort!(collect(factor(v)); by = first)
    if p <= b_climb || d >= 2
      # [BS11], Algorithm 1, step 4. The level k of j(E) on its p-volcano is
      # the power of p in u, so the power of p in w is reduced to p^k. E
      # itself is not moved: [BS11] allows replacing v by any multiple of u
      # that divides v (after Corollary 4). A prime above b_climb comes here
      # only when p^2 divides v, a case that Algorithm 1 leaves to the
      # reader.
      T = _modular_polynomial_table_for_conductor_prime(K, p, tables)
      k = _volcano_level(Fx, T, j, d)
      w = divexact(w, p^(d - k))
      continue
    end
    # [BS11], Algorithm 1, steps 6 and 7: Corollary 4 with k = 1, applied to
    # w in place of v. Here p divides w exactly once.
    D1 = divexact(w, p)^2 * d_K
    D2 = p^2 * d_K
    R, count1 = _separating_relation(D1, D2, d_K, v, characteristic(K), p,
                                     smoothness_exponent,
                                     max_nonzero_exponents,
                                     exponent_bound_power,
                                     smoothness_bound_growth, max_rounds, rng)
    # p divides u exactly when #R/D_E < #R/D1; otherwise p is removed from w.
    if _relation_count_by_walks(Fx, tables, j, R) >= count1
      w = divexact(w, p)
    end
  end
  # Now w = u.
  return w^2 * d_K
end

# The table of Phi_p over K for a prime p that divides v. If Phi_p cannot be
# computed, the error names p as the cause.
function _modular_polynomial_table_for_conductor_prime(
    K::FinField, p::ZZRingElem, tables::Dict{Int, <:MatElem})
  fits(Int, p) || throw(ArgumentError("The conductor prime $p needs the " *
    "classical modular polynomial of level $p, above typemax(Int)"))
  ell = Int(p)
  return get!(tables, ell) do
    try
      _modular_polynomial_table(K, ell)
    catch e
      e isa ArgumentError || rethrow()
      throw(ArgumentError("The conductor prime $p needs the classical " *
                          "modular polynomial of level $p: " * e.msg))
    end
  end
end

# The level of j on its ell-volcano of depth d >= 1, where T is the table of
# Phi_ell over the field of j ([Sut11], Section 4.1, FindLevel; [Koh96],
# Proposition 23 for every finite field). The level is the power of ell in
# the conductor of End(E): 0 on the surface, d on the floor.
#
# Why this is right. A vertex on the floor has one ell-isogeny; every other
# vertex has ell + 1, counted with multiplicity ([Koh96], Proposition 23). A
# vertex at level k < d has one neighbour one level up and the others one
# level down; on the surface, up to two neighbours are on the surface and the
# others are below. A path that never steps back reaches the floor:
#
# - in exactly d - k steps if it starts at a neighbour below;
# - in at least d - k + 2 steps if it starts at the neighbour above;
# - in at least d + 1 steps if it starts at a neighbour on the surface.
#
# If k > 0, at most one of any two neighbours is above j, so the shorter of
# two paths, cut off at d steps, has d - k steps. On the surface no path has
# fewer than d steps, which also gives level 0.
#
# j = 0 and 1728 are on the surface, since End(E) contains Z[zeta_3] or Z[i].
# No path steps onto them, because the parts of the isogeny graph that
# contain them need not be volcanoes ([Sut11], Section 4.1). The neighbours
# below are never 0 or 1728, so a path can always start.
#
# Ends: two paths of at most d steps.
function _volcano_level(Fx::PolyRing{E}, T::MatElem{E}, j::E,
                        d::Int) where {E <: FinFieldElem}
  _has_extra_automorphisms(j) && return 0
  ell = nrows(T) - 2
  nbrs = roots_with_multiplicities(_modular_polynomial_at(Fx, T, j))
  n = sum(last, nbrs; init = 0)
  @assert n == 1 || n == ell + 1
  n == 1 && return d
  steps = d
  cands = (r for (r, _) in nbrs if !_has_extra_automorphisms(r))
  for c in Iterators.take(cands, 2)
    steps = min(steps, _steps_to_floor(Fx, T, j, c, steps))
  end
  return d - steps
end

# The number of steps from j through its neighbour c to the floor of the
# volcano, or n + 1 if the floor is not reached within n steps. At each
# vertex the path takes the first neighbour that is neither the previous
# vertex nor 0 or 1728. Ends: at most n steps.
function _steps_to_floor(Fx::PolyRing{E}, T::MatElem{E}, j::E, c::E,
                         n::Int) where {E <: FinFieldElem}
  ell = nrows(T) - 2
  prev, cur = j, c
  for s in 1:n
    nbrs = roots_with_multiplicities(_modular_polynomial_at(Fx, T, cur))
    m = sum(last, nbrs; init = 0)
    @assert m == 1 || m == ell + 1
    m == 1 && return s
    s == n && break
    i = findfirst(((r, _),) -> r != prev && !_has_extra_automorphisms(r), nbrs)
    i === nothing && break
    prev, cur = cur, nbrs[i][1]
  end
  return n + 1
end

# Whether ell can be used as a prime of a relation ([BS11], Section 2.3):
# ell does not divide v*q, and ell splits in Q(sqrt(d_K)), that is,
# (d_K | ell) = 1. Then ell splits in every order whose conductor divides v,
# and every ell-isogeny from such a curve leads to a curve with the same
# endomorphism ring ([Koh96], Proposition 23).
function _is_relation_prime(ell::Int, d_K::ZZRingElem, v::ZZRingElem,
                            char::ZZRingElem)
  return ell != char && !is_divisible_by(v, ell) &&
         kronecker_symbol(d_K, ZZ(ell)) == 1
end

# A relation R that separates D1 from D2, that is, #R/D1 > #R/D2, together
# with #R/D1. It comes from FindRelation ([BS11], Section 3.4), unless the
# smoothness bound L(n)^mu of FindRelation is below 2, with
# n = sqrt(|D1|/3). Its factor base is then empty, and the relation is a
# single prime, as in the proof of [BS11], Proposition 5. This case
# includes n <= e, where L(n) is not defined.
function _separating_relation(D1::ZZRingElem, D2::ZZRingElem,
                              d_K::ZZRingElem, v::ZZRingElem,
                              char::ZZRingElem, p::ZZRingElem, mu::Real,
                              k0::Int, omega::Real, r::Real, max_rounds::Int,
                              rng::AbstractRNG)
  logn = log(Float64(abs(D1)) / 3) / 2
  if logn <= 1 || exp(mu * sqrt(logn * log(logn))) < 2
    return _single_prime_separating_relation(D1, D2, d_K, v, char, p)
  end
  return _smooth_separating_relation(D1, D2, d_K, v, char, p, mu, k0, omega,
                                     r, max_rounds, rng)
end

# The relation R = [(ell, 1)] for the least prime ell of a relation whose
# prime form is trivial in cl(D1) but not in cl(D2), together with
# #R/D1 = 2; then #R/D2 = 0.
#
# Ends: such primes exist, since the primes that split completely in the
# ring class field of D1 but not in that of D2 have positive density
# (Chebotarev's theorem; [BS11], proof of Proposition 5). The search stops
# with an error at typemax(Int).
function _single_prime_separating_relation(D1::ZZRingElem, D2::ZZRingElem,
                                           d_K::ZZRingElem, v::ZZRingElem,
                                           char::ZZRingElem, p::ZZRingElem)
  one1 = _class_group_one(D1)
  one2 = _class_group_one(D2)
  ell = 2
  while true
    if _is_relation_prime(ell, d_K, v, char) &&
       reduction(prime_form(D1, ZZ(ell))) == one1 &&
       reduction(prime_form(D2, ZZ(ell))) != one2
      return [(ell, 1)], 2
    end
    next = next_prime(ZZ(ell))
    fits(Int, next) || throw(ArgumentError("The search for a single-prime " *
      "relation at the conductor prime $p passed typemax(Int)"))
    ell = Int(next)
  end
end

# FindRelation(D1, D2) of [BS11], Section 3.4, with its parameters mu, k0,
# omega and r: a relation that separates D1 from D2, together with #R/D1.
# Each draw takes a random product of powers of prime forms; when the first
# coefficient of its reduced form factors over the factor base, the two
# factorizations give a relation. There are at most max_rounds rounds of 2m
# draws each.
function _smooth_separating_relation(D1::ZZRingElem, D2::ZZRingElem,
                                     d_K::ZZRingElem, v::ZZRingElem,
                                     char::ZZRingElem, p::ZZRingElem,
                                     mu::Real, k0::Int, omega::Real, r::Real,
                                     max_rounds::Int, rng::AbstractRNG)
  # n = sqrt(|D1|/3) bounds the first coefficient of a reduced form.
  logn = log(Float64(abs(D1)) / 3) / 2
  B = exp(mu * sqrt(logn * log(logn)))
  max_arity = 2 / mu * sqrt(logn)
  # 2m draws a round, with m = 1/rho(log n / log B) for the first B ([BS11],
  # step 1), rounded up; step 9 raises B and returns to step 2, so m is not
  # recomputed.
  draws = ceil(Int, 2 / dickman_rho(logn / log(B)))
  # Ends: max_rounds rounds of draws each.
  for _ in 1:max_rounds
    # The factor base: the primes of a relation up to B ([BS11], Section
    # 2.3). For each, its prime form (with b >= 0), the class of that form,
    # and the bound on |x_ell|.
    fb = [ell for ell in PrimesSet(2, floor(Int, B))
          if _is_relation_prime(ell, d_K, v, char)]
    forms = [prime_form(D1, ZZ(ell)) for ell in fb]
    classes = [reduction(f) for f in forms]
    bounds = [floor(Int, (B / ell)^omega) for ell in fb]
    base = FactorBase(ZZRingElem[ZZ(ell) for ell in fb])
    # With an empty factor base every draw would fail, so none is made.
    for _ in 1:(isempty(fb) ? 0 : draws)
      R = _random_relation(D1, fb, forms, classes, bounds, base, k0, rng)
      R === nothing && continue
      0 < length(R) < max_arity || continue
      count1 = _relation_count_in_class_group(R, D1)
      count1 > _relation_count_in_class_group(R, D2) && return R, count1
    end
    B *= r
  end
  throw(ArgumentError("The relation search for the conductor prime $p " *
                      "reached its limit of $max_rounds rounds"))
end

# One draw of FindRelation, steps 4 to 7 ([BS11], (5) and (6)), or nothing
# if the draw fails:
#
# 1. Choose min(k0, #fb) distinct primes of the factor base at random, and
#    for each an exponent x_ell, uniform in [-bound, bound]; all other
#    exponents are 0.
# 2. Compute the reduced form (a, b, c) of prod f_ell^(x_ell).
# 3. If a factors over the factor base as prod ell^(y_ell), return the
#    relation with exponents |x_ell - tau_ell y_ell|, where tau_ell = 1 or
#    -1 is given by b = tau_ell b_ell mod 2 ell.
function _random_relation(D1::ZZRingElem, fb::Vector{Int},
                          forms::Vector{QuadBin{ZZRingElem}},
                          classes::Vector{QuadBin{ZZRingElem}},
                          bounds::Vector{Int}, base::FactorBase{ZZRingElem},
                          k0::Int, rng::AbstractRNG)
  e = Dict{Int, Int}()
  norm = one(ZZ)
  f = _class_group_one(D1)
  for i in randperm(rng, length(fb))[1:min(k0, length(fb))]
    x = rand(rng, -bounds[i]:bounds[i])
    is_zero(x) && continue
    e[fb[i]] = x
    norm *= ZZ(fb[i])^abs(x)
    g = _class_group_pow(classes[i], abs(x))
    f = _class_group_mul(f, x > 0 ? g : _class_group_inv(g))
  end
  # A reduced form has a <= n, so if prod ell^|x_ell| <= n the two
  # factorizations may be the same, and the relation trivial.
  3 * norm^2 > abs(D1) || return nothing
  is_smooth(base, f[1]) || return nothing
  for (ell, y) in factor(base, f[1])
    i = searchsortedfirst(fb, Int(ell))
    b = forms[i][2]
    # For each ell dividing a, the ideal of the reduced form is divisible by
    # a power of one of the two primes above ell; b mod 2 ell tells which.
    tau = is_divisible_by(f[2] - b, 2 * ell) ? 1 : -1
    @assert tau == 1 || is_divisible_by(f[2] + b, 2 * ell)
    e[Int(ell)] = get(e, Int(ell), 0) - tau * y
  end
  return sort!([(ell, abs(x)) for (ell, x) in e if !is_zero(x)])
end

# #R/D, computed in cl(D): twice the number of signs tau with tau_1 = 1 and
# prod alpha_i^(tau_i e_i) = 1 ([BS11], (3)). Ends: 2^(k - 1) products.
function _relation_count_in_class_group(R::Vector{Tuple{Int, Int}},
                                        D::ZZRingElem)
  powers = [_class_group_pow(reduction(prime_form(D, ZZ(ell))), e)
            for (ell, e) in R]
  return 2 * _count_signed_products(_class_group_one(D), powers[1],
                                    powers, 2)
end

function _count_signed_products(one::QuadBin{ZZRingElem},
                                x::QuadBin{ZZRingElem},
                                powers::Vector{QuadBin{ZZRingElem}}, i::Int)
  i > length(powers) && return Int(x == one)
  y = powers[i]
  return _count_signed_products(one, _class_group_mul(x, y), powers, i + 1) +
         _count_signed_products(one, _class_group_mul(x, _class_group_inv(y)),
                                powers, i + 1)
end

# #R/D_E, computed by isogeny walks from j = j(E): CountRelation(E, R) of
# [BS11], Section 2.3. The first pair is walked in one direction only
# (tau_1 = 1), each later pair in both directions from every vertex reached;
# the result is twice the number of walks that end at j. The pairs are taken
# in decreasing order of e_i ell_i^2, the cost of their walks, as [BS11]
# recommends (Sections 2.2 and 2.3). Ends: 2^(k - 1) walks of sum e_i steps
# each.
function _relation_count_by_walks(Fx::PolyRing{E},
                                  tables::Dict{Int, <:MatElem}, j::E,
                                  R::Vector{Tuple{Int, Int}}) where {E}
  K = base_ring(Fx)
  R = sort(R; by = ((ell, e),) -> ZZ(e) * ell^2, rev = true)
  Ts = [get!(() -> _modular_polynomial_table(K, ell), tables, ell)
        for (ell, _) in R]
  j1 = first(_isogenous_j_invariants(Fx, Ts[1], j))
  start = _walk_isogeny_cycle(Fx, Ts[1], j, j1, R[1][2])
  return 2 * _count_walks_ending_at(Fx, Ts, R, j, start, 2)
end

function _count_walks_ending_at(Fx::PolyRing{E}, Ts::Vector,
                                R::Vector{Tuple{Int, Int}}, j::E, cur::E,
                                i::Int) where {E}
  i > length(R) && return Int(cur == j)
  a, b = _isogenous_j_invariants(Fx, Ts[i], cur)
  return _count_walks_ending_at(Fx, Ts, R, j,
                                _walk_isogeny_cycle(Fx, Ts[i], cur, a,
                                                    R[i][2]), i + 1) +
         _count_walks_ending_at(Fx, Ts, R, j,
                                _walk_isogeny_cycle(Fx, Ts[i], cur, b,
                                                    R[i][2]), i + 1)
end

# The two roots of Phi_ell(X, j), counted with multiplicity: for a prime ell
# of a relation, j has exactly two ell-isogenies ([BS11], Theorem 2).
function _isogenous_j_invariants(Fx::PolyRing{E}, T::MatElem{E},
                                 j::E) where {E}
  rs = roots_with_multiplicities(_modular_polynomial_at(Fx, T, j))
  nbrs = [r for (r, m) in rs for _ in 1:m]
  @assert length(nbrs) == 2
  return nbrs[1], nbrs[2]
end

# The end j_e of the walk WalkCycle(j_0, ell, e) of [BS11], Section 2.3,
# given its first step j_1. Each next j-invariant is the root of
# Phi_ell(X, j_s) / (X - j_(s - 1)); [BS11] divides once even when
# j_(s - 1) is a double root. Ends: e - 1 steps.
function _walk_isogeny_cycle(Fx::PolyRing{E}, T::MatElem{E}, j0::E, j1::E,
                             e::Int) where {E}
  X = gen(Fx)
  prev, cur = j0, j1
  for _ in 2:e
    prev, cur = cur, _only_root(divexact(_modular_polynomial_at(Fx, T, cur),
                                         X - prev))
  end
  return cur
end

################################################################################
#
#  Over a number field: [CS24], Algorithm 2
#
################################################################################

# The keyword argument min_prime is p_min of Algorithm 2 of [CS24]; nothing
# means the printed value. Every p_min >= 0 gives the same result
# (Remark 32).
function _cm_discriminant(E::EllipticCurve{<:Union{QQFieldElem, NumFieldElem}};
                          min_prime::Union{Nothing, IntegerUnion} = nothing)
  @req min_prime === nothing || min_prime >= 0 "The least prime must be " *
    "nonnegative"
  j = j_invariant(E)
  # End(E) contains Z[zeta_3] or Z[i], which are maximal orders ([CS24],
  # Section 2).
  is_zero(j) && return ZZ(-3)
  j == 1728 && return ZZ(-4)
  H = absolute_minpoly(j)
  # The j-invariant of a curve with CM is an algebraic integer ([CS24],
  # Section 1).
  all(c -> isone(denominator(c)), coefficients(H)) ||
    throw(ArgumentError("E has no CM"))
  Zx, _ = polynomial_ring(ZZ, :X; cached = false)
  HZ = Zx(map(numerator, collect(coefficients(H))))
  h = degree(HZ)
  # The powers of 2 that divide h and have the same parity as h.
  powers_of_2 = [2^i for i in 0:valuation(h, 2) if iseven(h - 2^i)]
  p_min = min_prime === nothing ?
          ceil(ZZRingElem, 37 * h^2 * (log(log(h + 1)) + 4)^4) : ZZ(min_prime)
  # Characteristics 2 and 3 are never needed ([CS24], Section 2).
  p = next_prime(max(p_min, ZZ(5)) - 1)
  # Ends: the loop stops at the first prime of degree one in Q[X]/(H) at
  # which a curve with j-invariant a root of H has good ordinary reduction
  # ([CS24], Theorem 30). These primes have density at least 1/(2h)
  # ([CS24], Proposition 18). The primes stop with an error once 4p, which
  # bounds |D| in step 10, exceeds typemax(Int).
  while 4 * p <= typemax(Int)
    D = _cm_discriminant_at_prime(HZ, h, powers_of_2, Int(p))
    D === nothing || return D
    p = next_prime(p)
  end
  throw(ArgumentError("No suitable prime p with 4p <= typemax(Int) was " *
                      "found"))
end

# Steps 1 to 10 of [CS24], Algorithm 2, at the prime p. Returns D if
# H = H_D, nothing if p does not decide, and raises an error if H is not a
# Hilbert class polynomial.
function _cm_discriminant_at_prime(H::ZZPolyRingElem, h::Int,
                                   powers_of_2::Vector{Int}, p::Int)
  F = Native.GF(p; cached = false)
  Fx, X = polynomial_ring(F, :X; cached = false)
  Hp = change_base_ring(F, H; parent = Fx)
  g = gcd(Hp, powermod(X, p, Hp) - X)
  d = degree(g)
  d == 0 && return nothing
  isone(gcd(Hp, derivative(Hp))) || return nothing
  d < h && !(d in powers_of_2) && throw(ArgumentError("E has no CM"))
  jp = first(roots(g))
  Ep = elliptic_curve_from_j_invariant(jp)
  is_supersingular(Ep) && return nothing
  D = _cm_discriminant_from_class_number(Ep, h)
  D === nothing && throw(ArgumentError("E has no CM"))
  H == hilbert_class_polynomial(Int(D), parent(H)) ||
    throw(ArgumentError("E has no CM"))
  return D
end

# Step 8 of [CS24], Algorithm 2, as in Remark 33: the discriminant of End(E)
# for an ordinary curve E over F_p, assuming its class number is h; nothing
# if no discriminant qualifies. Write a_p^2 - 4p = v^2 d_0. The
# discriminant is f^2 d_0 for a divisor f of v with h(f^2 d_0) = h. If
# several f qualify, they are told apart by the cofactors v/f: for each
# prime ell of a cofactor, the level of j(E) on its ell-volcano is the power
# of ell in the conductor of End(E). j(E) = 0 or 1728 is on every surface.
function _cm_discriminant_from_class_number(E::EllipticCurve{fpFieldElem},
                                            h::Int)
  F = base_field(E)
  a = trace_of_frobenius(E)
  d_pi = a^2 - 4 * characteristic(F)
  d_0 = fundamental_discriminant(d_pi)
  v = isqrt(divexact(d_pi, d_0))
  h_0 = _fundamental_class_number(d_0)
  cofactors = ZZRingElem[divexact(v, f) for f in divisors(v)
               if _order_class_number(d_0, h_0, f) == h]
  isempty(cofactors) && return nothing
  if length(cofactors) > 1
    j = j_invariant(E)
    Fx, _ = polynomial_ring(F, :X; cached = false)
    ells = ZZRingElem[]
    for c in cofactors, ell in prime_divisors(c)
      ell in ells || push!(ells, ell)
    end
    sort!(ells)
    # Ends: one step for each prime of the cofactors. Two different
    # cofactors differ at a prime that divides one of them, and at that
    # prime at most one of them agrees with the level, so at most one
    # cofactor remains.
    for ell in ells
      dv = valuation(v, ell)
      k = _volcano_level(Fx, _modular_polynomial_table(F, Int(ell)), j, dv)
      filter!(c -> valuation(c, ell) == dv - k, cofactors)
      length(cofactors) <= 1 && break
    end
    isempty(cofactors) && return nothing
  end
  @assert length(cofactors) == 1
  return divexact(v, cofactors[1])^2 * d_0
end

# h(d_0) for a fundamental discriminant d_0 < 0: the number of reduced
# primitive forms of discriminant d_0, which does not depend on the
# generalized Riemann hypothesis.
function _fundamental_class_number(d_0::ZZRingElem)
  return ZZ(length(binary_quadratic_form_representatives(d_0;
                                                         primitive = true)))
end

# h(f^2 d_0) from h_0 = h(d_0), for a fundamental discriminant d_0 < 0
# ([Cox22], Theorem 7.24):
#
#   h(f^2 d_0) = h_0 f / [O_K^* : O^*] prod_{ell | f} (1 - (d_0 | ell) / ell).
#
# For f > 1 the unit index [O_K^* : O^*] is 3 if d_0 = -3, 2 if d_0 = -4,
# and 1 otherwise.
function _order_class_number(d_0::ZZRingElem, h_0::IntegerUnion,
                             f::ZZRingElem)
  isone(f) && return ZZ(h_0)
  n = f
  for ell in prime_divisors(f)
    n = divexact(n, ell) * (ell - kronecker_symbol(d_0, ell))
  end
  d_0 == -3 && return divexact(n, 3) * h_0
  d_0 == -4 && return divexact(n, 2) * h_0
  return n * h_0
end
