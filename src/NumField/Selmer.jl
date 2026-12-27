# Let U be the unit group of the maximal order of K, let C = Cl(K), and
# let C_S be the quotient of C by the classes of the primes in S.
#
#   0 -> U/U^n -> K(empty,n) -> C[n] -> 0
#   0 -> K(empty,n) -> K(S,n) -> V -> 0
#   0 -> V -> (Z/nZ)^S -> C/nC -> C_S/nC_S -> 0
#
# The map to C[n] sends the class of x to [A] when (x) = A^n.
# The map to V records the valuations at S modulo n. In the last
# sequence, the basis vector for P maps to the class of P modulo nC.
#
# The first sequence always splits. If [A] is a class group generator of
# order d and A^d = (a), the class of a^(n/g) lifts [A^(d/g)] and has order
# g = gcd(d,n). All three sequences split for squarefree n.
#
# The second and third can be nonsplit.
#
# The first sequence is the S = empty case of the Kummer sequence in
# Cremona and Lingham, Exp. Math. 16 (2007), Sec. 2.
# https://johncremona.github.io/papers/egros.pdf
# For exponent two, see Stoll, Acta Arith. 98 (2001), Sec. 4, Lemma 4.9
# and Steps (3.1)-(3.2.3), https://doi.org/10.4064/aa98-3-4.
# For prime exponents, see Cohen, Advanced Topics in Computational Number
# Theory (2000), Prop. 5.2.8, Thm. 5.2.9 and Alg. 5.3.11.
# https://doi.org/10.1007/978-1-4419-8489-0

@doc raw"""
    selmer_group(K, n::Int, S = []; check::Bool = true, algo::Symbol = :raw)
    selmer_group(n::Int, S; check::Bool = true, algo::Symbol = :raw)

Return the group $K(S,n)$ and a map from it to representatives in $K$.
Here $n$ is positive, and $K(S,n)$ consists of the classes of nonzero
$x \in K$ modulo $n$-th powers for which $n$ divides $v_P(x)$ at every
finite prime $P$ outside $S$.

Use `preimage(m, x)` to return the class of a representative $x$.
By default this checks the valuation condition. With `check = false`,
the caller guarantees that $x$ represents a class in $K(S,n)$.
Set `algo = :compRep` to reduce representatives modulo $n$-th powers.

See also [`selmer_group_fac_elem`](@ref).

# Examples

```jldoctest
julia> G, m = selmer_group(QQ, 4, [2]);

julia> elementary_divisors(G)
2-element Vector{ZZRingElem}:
 2
 4

julia> preimage(m, QQ(-2//81)) == preimage(m, QQ(-2))
true
```
"""
function selmer_group(K::Union{AbsSimpleNumField, QQField}, n::Int,
                      S::AbstractVector = []; kwargs...)
  return _evaluated_selmer_map(selmer_group_fac_elem(K, n, S; kwargs...))
end

function selmer_group(n::Int, S::AbstractVector; kwargs...)
  return _evaluated_selmer_map(selmer_group_fac_elem(n, S; kwargs...))
end

function _evaluated_selmer_map((G, m))
  R = codomain(m)
  return G, map_from_func(G, base_ring(R), x -> evaluate(m(x)),
                           x -> preimage(m, R(x)))
end

@doc raw"""
    selmer_group_fac_elem(K, n::Int, S = []; check::Bool = true,
                         algo::Symbol = :raw)
    selmer_group_fac_elem(n::Int, S; check::Bool = true, algo::Symbol = :raw)

Like [`selmer_group`](@ref), with factored representatives in
`FacElemMon(K)`.
"""
function selmer_group_fac_elem(K::AbsSimpleNumField, n::Int,
                               S::AbstractVector = [];
                               check::Bool = true, algo::Symbol = :raw)
  @req n > 0 "The exponent must be positive"
  @req algo in (:raw, :compRep) "Unknown representative algorithm"
  @req all(P -> P isa AbsSimpleNumFieldOrderIdeal, S) "Expected prime ideals"
  R = FacElemMon(K)
  if !isempty(S)
    O = order(first(S))
    @req nf(O) === K && is_maximal(O) "Expected a maximal order of the field"
    @req all(P -> order(P) === O && is_prime(P), S) "Expected primes in the same maximal order"
  end
  if n == 1
    G = abelian_group(Int[])
    m = map_from_func(G, R, _ -> R(), _ -> zero(G))
    return _selmer_map(m)
  end

  O = isempty(S) ? maximal_order(K) : order(first(S))
  _, mC = class_group(O)
  m0 = _selmer_kernel_map(mC, R, n, check)
  m = if isempty(S)
    m0
  else
    primes = AbsSimpleNumFieldOrderIdeal[P for P in unique(S)]
    mV = _selmer_valuation_map(mC, m0, n, primes, check)
    exact_sequence(m0, mV)
  end

  if algo == :compRep
    # The lifts can have support outside S, with valuations divisible by n.
    return _selmer_map(m, x -> reduce_mod_powers(x, n))
  end
  return _selmer_map(m)
end

function selmer_group_fac_elem(n::Int,
                               S::AbstractVector{<:AbsSimpleNumFieldOrderIdeal};
                               kwargs...)
  @req !isempty(S) "Specify the number field when S is empty"
  return selmer_group_fac_elem(nf(order(first(S))), n, S; kwargs...)
end

function _selmer_map(m, reduce_rep = identity)
  A, R = domain(m), codomain(m)
  function to_field(g)
    return iszero(g) ? R() : reduce_rep(m(g))
  end
  function to_group(x)
    @req all(!iszero(b) || iszero(e) for (b, e) in x) "Zero is not a Selmer representative"
    return preimage(m, x)
  end
  G, iso = snf(A)
  return G, iso * map_from_func(A, R, to_field, to_group)
end

function _selmer_kernel_map(mC, R, n, check)
  C = domain(mC)
  ideals = FacElemMon(codomain(mC))
  O = order(ideals)
  K = base_ring(R)

  U, mU = unit_group_fac_elem(O)
  Un, qU = quo(U, n, false)
  d = elementary_divisors(C)
  g = gcd.(d, n)
  indices = findall(!isone, g)
  T = abelian_group(g[indices])
  if !isempty(indices)
    _assure_princ_gen(mC)
  end
  steps = [divexact(d[i], g[i]) for i in indices]
  roots = [mC.princ_gens[i][1]^s for (i, s) in zip(indices, steps)]
  lifts = [mC.princ_gens[i][2]^divexact(n, g[i]) for i in indices]
  A, projections, injections = biproduct(Un, T)
  A0, iso = snf(A)

  function lift(a)
    u, t = projections[1](a), projections[2](a)
    x = mU(preimage(qU, u))
    for j in eachindex(lifts)
      if !iszero(t[j])
        mul!(x, x, lifts[j]^t[j])
      end
    end
    return x
  end

  function coordinates(x)
    if !check && is_trivial(A0)
      return zero(A)
    end
    x = RelSaturate._mod_exponents(x, n)
    ok, B = is_power(evaluate(ideal(O, x)), n)
    @req ok "Valuations outside S must be divisible by the Selmer exponent"
    N = numerator(B, copy = false)
    c = isempty(indices) ? zero(C) : preimage(mC, N)
    t = T([divexact(c[i], s) for (i, s) in zip(indices, steps)])
    if is_trivial(Un)
      return injections[2](t)
    end

    # B = N/(denominator(B)). Remove the ideal roots of the class lifts
    # from N and principalize the remaining ideal to obtain a unit.
    I = ideals(N)
    for j in eachindex(lifts)
      if !iszero(t[j])
        x = x * lifts[j]^-t[j]
        I = I * roots[j]^-t[j]
      end
    end
    a = principal_generator_fac_elem(I)
    u = x * (R(K(denominator(B, copy = false))) * inv(a))^n
    return injections[1](qU(preimage(mU, u))) + injections[2](t)
  end

  return iso * map_from_func(A, R, lift, coordinates)
end

function _selmer_valuation_map(mC, m0, n, S, check)
  C, R = domain(mC), codomain(m0)
  Q, qC = quo(C, n, false)
  F = abelian_group(fill(n, length(S)))
  classes = [preimage(mC, P) for P in S]
  V0, j0 = kernel(hom(F, Q, map(qC, classes)), false)
  V, iso = snf(V0)
  j = iso * j0
  ideals = FacElemMon(codomain(mC))
  times_n = n * id_hom(C)

  function lift_prime_product(v)
    e = ZZRingElem[v[i] for i in eachindex(S)]
    I = FacElem(base_ring(ideals), S, e; parent = ideals)
    c = sum((e[i]*classes[i] for i in eachindex(S)); init = zero(C))
    J = mC(preimage(times_n, c))
    return principal_generator_fac_elem(I * ideals(J)^(-n))
  end
  lifts = [lift_prime_product(j(v)) for v in gens(V)]

  function lift(v)
    return prod((lifts[i]^v[i] for i in eachindex(lifts) if !iszero(v[i]));
                init = R())
  end

  function coordinates(x)
    v = preimage(j, F(ZZRingElem[valuation(x, P) for P in S]))
    if check && is_trivial(domain(m0))
      # exact_sequence uses only this inverse when the kernel is trivial.
      preimage(m0, x * inv(lift(v)))
    end
    return v
  end

  return map_from_func(V, R, lift, coordinates)
end

function selmer_group_fac_elem(::QQField, n::Int, S::AbstractVector = [];
                               check::Bool = true, algo::Symbol = :raw)
  @req n > 0 "The exponent must be positive"
  @req algo in (:raw, :compRep) "Unknown representative algorithm"
  @req all(p -> p isa IntegerUnion && p > 1 && is_prime(ZZ(p)), S) "Expected positive rational primes"
  primes = unique(ZZRingElem[p for p in S])
  if iseven(n)
    pushfirst!(primes, ZZ(-1))
  end
  return _rational_selmer_group(n, primes, check)
end

function selmer_group_fac_elem(n::Int, S::AbstractVector{<:IntegerUnion};
                               kwargs...)
  return selmer_group_fac_elem(QQ, n, S; kwargs...)
end

# The sign, when requested, is represented by -1 in the list of generators.
function _rational_selmer_group(n, S, check)
  R = FacElemMon(QQ)
  G = abelian_group([p == -1 ? 2 : n for p in S])
  bases = QQ.(S)
  function lift(g)
    return FacElem(QQ, bases, ZZRingElem[g[i] for i in eachindex(S)]; parent = R)
  end
  function coordinates(x)
    v = ZZRingElem[p == -1 ? sign(x) < 0 : valuation(x, p) for p in S]
    g = G(v)
    if check
      @req is_power(x * inv(lift(g)), n)[1] "Not a Selmer representative"
    end
    return g
  end
  return _selmer_map(map_from_func(G, R, lift, coordinates))
end

@doc raw"""
    pselmer_group_fac_elem(p::Int, S; check::Bool = true, algo::Symbol = :raw)

Return the prime-exponent Selmer group with factored representatives.
For prime ideals, this is [`selmer_group_fac_elem`](@ref) with exponent $p$.
For rational primes, include `-1` in $S$ to request the sign factor when
$p = 2$.

# Example
```jldoctest
julia> K, a = wildanger_field(3, 13);

julia> O = maximal_order(K);

julia> S = collect(keys(factor(6*O)));

julia> G, m = pselmer_group_fac_elem(2, S);

julia> H, n = pselmer_group_fac_elem(2, [-1, 2, 3]);

julia> h = hom(G, H, [preimage(n, Hecke.factored_norm(m(g), parent = codomain(n))) for g in gens(G)]);

julia> kernel(h);
```
"""
function pselmer_group_fac_elem(p::Int,
                                S::AbstractVector{<:AbsSimpleNumFieldOrderIdeal};
                                check::Bool = true, algo::Symbol = :raw)
  @req p > 1 && is_prime(p) "The exponent must be prime"
  return selmer_group_fac_elem(p, S; check, algo)
end

function pselmer_group_fac_elem(p::Int, S::AbstractVector{<:IntegerUnion};
                                check::Bool = true, algo::Symbol = :raw)
  @req p > 1 && is_prime(p) "The exponent must be prime"
  @req algo in (:raw, :compRep) "Unknown representative algorithm"
  @req all(q -> (q == -1 && p == 2) || (q > 1 && is_prime(ZZ(q))), S) "Expected rational primes, with -1 allowed for exponent 2"
  return _rational_selmer_group(p, unique(ZZRingElem[q for q in S]), check)
end

@doc raw"""
    pselmer_group(p::Int, S; check::Bool = true, algo::Symbol = :raw)

Like [`pselmer_group_fac_elem`](@ref), with evaluated representatives.
"""
function pselmer_group(p::Int, S::AbstractVector; kwargs...)
  return _evaluated_selmer_map(pselmer_group_fac_elem(p, S; kwargs...))
end
