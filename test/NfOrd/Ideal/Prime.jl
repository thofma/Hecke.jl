@testset "PrimeIdealsSet" begin
  Qx, x = QQ["x"]
  K, a = number_field(x - 1, "a")
  O = maximal_order(K)

  S = @inferred PrimeIdealsSet(O, 2, 100)
  @test 25 == @inferred length(collect(S))

  S = @inferred PrimeIdealsSet(O, 2, 100, indexdivisors = false, ramified = false, degreebound = 100, coprimeto = 3*5*7)
  @test 22 == @inferred length(collect(S))

  K, a = number_field(x^2 - 5, "a")
  O = maximal_order(K)

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100))
  @test 35 == @inferred length(collect(S))
  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), indexdivisors = false)
  @test 34 == @inferred length(collect(S))
  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), indexdivisors = false, ramified = false)
  @test 33 == @inferred length(collect(S))
  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), indexdivisors = false, ramified = false, degreebound = 1)
  @test 20 == @inferred length(collect(S))

  K, a = number_field(x^5 - x + 1, "a")
  O = maximal_order(K)

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100))
  @test 51 == @inferred length(collect(S))

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), degreebound = 1)
  @test 18 == @inferred length(collect(S))
  SS = collect(S)

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), -1, degreebound = 1)
  z = 1
  T = AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}[]
  for P in S
    push!(T, P)
    if z == 18
      break
    end
    z += 1
  end
  @test T == SS

  P = prime_decomposition(O, 2)[1][1]
  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), coprimeto = P)
  @test 50 == @inferred length(collect(S))

  el = Hecke.find_elem_of_valuation_1(P, P^2)
  @test valuation(el, P) == 1

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), coprimeto = 2)
  @test 49 == @inferred length(collect(S))

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), coprimeto = ZZRingElem(6))
  @test 48 == @inferred length(collect(S))

  S = @inferred PrimeIdealsSet(O, ZZRingElem(2), ZZRingElem(100), coprimeto = O(30))
  @test 47 == @inferred length(collect(S))

  @test_throws ErrorException PrimeIdealsSet(O, ZZRingElem(-1), ZZRingElem(1))
  @test_throws ErrorException PrimeIdealsSet(O, ZZRingElem(1), -2)
  @test_throws ErrorException PrimeIdealsSet(O, ZZRingElem(1), 2, coprimeto = "bla")
end


@testset "PrimeIdealsSet" begin
  l = Hecke.primes_up_to(20)
  for i = 2:length(l)
    d = l[i]
    K = quadratic_field(d)[1]
    OK = maximal_order(K)
    p = next_prime(ZZRingElem(10)^70)
    while length(prime_decomposition_type(OK, p)) != 2
      p = next_prime(p)
    end
    P = prime_decomposition(OK, p)[1][1]
    @test valuation(P.gen_two, P) == 1
  end

  _, x = polynomial_ring(QQ, cached = false)
  K = number_field(x^4 + 2*x^3 - 35*x^2 - 36*x + 5, "a", cached = false)[1]
  OK = maximal_order(K)
  @assert length(prime_decomposition_type(OK, 3)) == 2
  @assert length(prime_decomposition_type(OK, 5)) == 4
end

@testset "Approximation at real places" begin
  # Check the supplied signs and congruence of the correction factor.
  K, a = quadratic_field(2)
  O = maximal_order(K)
  I = ideal(O, 3)
  places = real_places(K)
  vals = [!is_positive(a, p) for p in places]
  for (x, to_field) in ((a, identity), (FacElem(a), evaluate))
    @test isone(to_field(Hecke.approximate_factor(x, I, places, [true, true])))
    c = Hecke.approximate_factor(x, I, places, vals)
    @test [is_positive(c, p) for p in places] == vals
    @test O(to_field(c) - 1) in I

    b = Hecke.approximate(x, I, places)
    @test is_positive(b, places)
    @test O(to_field(b) - a) in I
  end

  p = first(places)
  c = Hecke.approximate_factor(a, I, [p, p], [false, false])
  @test sign(c, p) == -1
  @test O(c - 1) in I
  @test_throws ArgumentError Hecke.approximate_factor(a, I, [p, p], [true, false])
  @test_throws ArgumentError Hecke.approximate_factor(a, I, [p], Bool[])

  zero_ideal = ideal(O, 0)
  @test isone(Hecke.approximate_factor(a, zero_ideal, [p], [true]))
  @test_throws ArgumentError Hecke.approximate_factor(a, zero_ideal, [p], [false])

  @testset "Unit ideal" begin
    # Replay a zero first sample using the current Julia version's RNG.
    unit_ideal = ideal(O, 1)
    seed = findfirst(1:10_000) do trial
      Random.seed!(trial)
      return iszero(1 + rand(unit_ideal, 5))
    end
    @test seed !== nothing
    Random.seed!(seed)
    c = Hecke.approximate_factor(a, unit_ideal, [p], [false])
    @test sign(c, p) == -1
  end
end

@testset "prime_ideals_over" begin
  K, = quadratic_field(-23)
  OK = maximal_order(K)
  @test length(prime_ideals_over(OK, [2, 3, 5])) == 5
  @test length(prime_ideals_over(OK, [2, 3, 5]; degree_limit = 1)) == 4

  # the progress message is only built at this verbosity level
  Hecke.set_verbosity_level(:ClassGroup, 2)
  lp = try
    redirect_stdout(devnull) do
      prime_ideals_over(OK, [2, 3, 5])
    end
  finally
    Hecke.set_verbosity_level(:ClassGroup, 0)
  end
  @test length(lp) == 5
end

@testset "Subgroups at finite places" begin
  K, a = quadratic_field(-1)
  O = maximal_order(K)
  G, mG = automorphism_group(K)

  # Also exercise a group type whose sub constructor has no complete keyword.
  A = abelian_group([2])
  identity = id_hom(K)
  sigma = hom(K, K, -a)
  mA = MapFromFunc(A, codomain(mG),
                  g -> iszero(g) ? identity : sigma,
                  f -> f(a) == a ? zero(A) : A[1])

  for m in (mG, mA)
    for (p, d, i, r) in [(2, 2, 2, 2), (3, 2, 1, 1), (5, 1, 1, 1)]
      P = prime_decomposition(O, p)[1][1]
      groups = [decomposition_group(K, P, m),
                inertia_subgroup(K, P, m),
                ramification_group(K, P, 0, m),
                ramification_group(K, P, 1, m),
                ramification_group(K, P, 2, m)]
      for ((H, mH), n) in zip(groups, [d, i, i, r, 1])
        @test order(H) == n
        @test codomain(mH) === domain(m)
        @test Set(m(mH(h))(a) for h in H) == Set(n == 2 ? [a, -a] : [a])
      end
    end
  end
end

@testset "Prime Decomposition (AbsSimple)" begin
  # Q(sqrt(-5))
  K, a = quadratic_field(-5, cached = false)
  OK = maximal_order(K)
  # 3 splits: x^2 + 5 = (x+1) * (x+2)
  # Norm(a+2) == 9: this hits the code path ensuring p-normal presentation
  for (P, e) in prime_decomposition(OK, 3)
    @test e == 1
    @test P.splitting_type == (1,1)
    @test P.gen_one == 3

    b = P.gen_two
    @test b in (1+a, 5+a)
    b_norm = norm(b)
    @test mod(b_norm, 3) == 0
    @test mod(b_norm, 9) != 0

    @test Hecke.defines_2_normal(P)
  end

  # 2 is ramified: x^2 + 5 = (x+1)^2
  P, e = only(prime_decomposition(OK, 2))
  @test e == 2
  @test P.splitting_type == (2,1)
  @test P.gen_one == 2
  @test Hecke.defines_2_normal(P)

  # 11 is inert (so we know it is principal)
  P, e = only(prime_decomposition(OK, 11))
  @test e == 1
  @test P.splitting_type == (1,2)
  @test P.is_principal == 1
  @test P.gen_one == 11
  @test P.princ_gen == 11

  # Dedekind's Cubic Field: 2 is index divisor
  x = QQ[:x][2]
  K, a = number_field(x^3 - x^2 - 2*x - 8, cached = false)
  OK = maximal_order(K)

  PP = prime_decomposition(OK, 2)
  @test length(PP) == 3
  for (P, e) in PP
    @test e == 1
    @test P.splitting_type == (1,1)
    @test P.gen_one == 2
    @test Hecke.defines_2_normal(P)
  end

  # non-monic polynomial: 2 is ramified (same as in x^2+2)
  K, a = number_field(2*x^2 + 1, cached = false)
  OK = maximal_order(K)

  P, e = only(prime_decomposition(OK, 2))
  @test e == 2
  @test P.splitting_type == (2,1)
  @test P.gen_one == 2
  @test Hecke.defines_2_normal(P)

  # non-monic polynomial, too large for random search (condition in Hecke._decomposition)
  K, a = number_field(2*x^10 + 1, cached = false)
  OK = maximal_order(K)

  # 2 is fully ramified (same as in x^10+2^9)
  # this tests the case of having exactly one prime above p
  P, e = only(prime_decomposition(OK, 2))
  @test e == 10
  @test P.splitting_type == (10,1)
  @test P.gen_one == 2
  @test Hecke.defines_2_normal(P)

  # 3 has 4 unramified primes above it (same as in x^10+2^9) [inertia degrees: 1+1+4+4]
  PP = prime_decomposition(OK, 3)
  @test length(PP) == 4
  for (P, e) in PP
    @test e == 1
    @test P.splitting_type[2] in (1,4)
    @test P.gen_one == 3
    @test Hecke.defines_2_normal(P)
  end
end

# Count distinct degree-one primes without changing the order or cached ideals.
@testset "Number of degree-one primes" begin
  Qx, x = polynomial_ring(QQ, "x")

  function degree_one_snapshot(O)
    cached = [(deepcopy(p), [(deepcopy(P.gen_one), deepcopy(P.gen_two),
                             P.splitting_type, e) for (P, e) in lp])
              for (p, lp) in sort!(collect(O.index_div); by = first)]
    return (deepcopy(defining_polynomial(Hecke.nf(O))), basis(O),
            basis_matrix(O), deepcopy(discriminant(O)), Hecke.gen_index(O),
            cached)
  end

  function check_degree_one_count(O, p, expected)
    decomposition = prime_decomposition(O, p; cached = true)
    @test count(P -> degree(P[1]) == 1, decomposition) == expected
    @test count(P -> P[1] == 1, prime_decomposition_type(O, p)) == expected
    before = degree_one_snapshot(O)
    inputs = p isa Int ? (p, Int32(p), BigInt(p), ZZ(p)) : (p, BigInt(p))
    for q in inputs
      q_before = deepcopy(q)
      actual = Hecke._number_of_degree_one_primes(O, q)
      @test actual isa Int
      @test actual == expected
      @test q == q_before
      @test degree_one_snapshot(O) == before
      @test Hecke._number_of_degree_one_primes(O, q) == expected
    end
    q = deepcopy(ZZ(p))
    actual = Hecke._number_of_degree_one_primes(O, q)
    add!(q, q, 2)
    @test actual == expected
    @test degree_one_snapshot(O) == before
  end

  examples = ((x - 1, 2, 1), (x^2 + 1, 2, 1), (x^2 + 1, 3, 0),
              (x^2 + 1, 5, 2), (x^3 - 2, 5, 1), (x^3 - 2, 7, 0),
              (x^3 - 2, 31, 3), (x^4 + x + 2, 2, 2),
              (x^3 - x^2 - 2*x - 8, 2, 3), (2*x^2 + 1, 2, 1),
              (2*x^2 + 1, 3, 2), (2*x^2 + 1, 5, 0),
              (x^2 - 1//2, 2, 1), (x^2 - 1//2, 7, 2))
  for (f, p, expected) in examples
    K, _ = number_field(f; cached = false)
    O = maximal_order(K)
    check_degree_one_count(O, p, expected)
  end

  K, _ = number_field(x^2 - 5; cached = false)
  O = equation_order(K)
  @test !is_maximal(O)
  check_degree_one_count(O, 3, 0)
  check_degree_one_count(O, 11, 2)

  K, _ = number_field(x^2 + 1; cached = false)
  O = maximal_order(K)
  p = next_prime(ZZ(2)^65)
  check_degree_one_count(O, p, isone(mod(p, 4)) ? 2 : 0)
end

@testset "Prime Decomposition (AbsNonSimple)" begin
  x = QQ[:x][2]

  # 3 is index divisor, degree is too large for random search, has two prime ideals above it
  # hits the Belabas algorithm implementation in Hecke._decomposition
  K, (a,b) = number_field([x^3 + 8*x^2 + 2*x + 1, x^3 - 5], cached = false, check = false);
  OK = maximal_order(K);
  PP = prime_decomposition(OK, 3)
  @test length(PP) == 2
  for (P, e) in PP
    @test e in (3,6)
    @test P.gen_one == 3
    @test Hecke.defines_2_normal(P)
  end

  # A random weak second generator at 521 can have valuation greater than one.
  # Repeat the decomposition to exercise the randomized search.
  for _ in 1:20
    PP = prime_decomposition(OK, 521)
    @test sort([(e, degree(P)) for (P, e) in PP]) == [(1, 1), (1, 2), (2, 1), (2, 2)]
    for (P, e) in PP
      @test !iszero(mod(norm(P.gen_two), 521*norm(P)))
      @test valuation(anti_uniformizer(P), P) == -1
      @test valuation(K(521), P) == e
    end
  end
end

@testset "Equality of prime ideals (AbsNonSimple)" begin
  # distinct primes over the same unramified p compare unequal
  x = QQ[:x][2]
  K, = number_field([x^2 - 2, x^2 - 3])
  OK = maximal_order(K)
  lp = prime_decomposition(OK, 23)
  @test length(lp) == 4
  for (P, _) in lp, (Q, _) in lp
    @test (P == Q) == (P === Q)
  end
end

@testset "Prime decomposition along an embedding" begin
  # P*O_L for primes P of k ramified, split and inert over QQ, small and large
  x = QQ[:x][2]
  L, c = number_field(x^4 - 2)
  k, m = subfield(L, [c^2])
  OL = maximal_order(L)
  Ok = maximal_order(k)
  ps = ZZRingElem[2, 3, 7]
  q = next_prime(ZZ(2)^70)
  for split in (true, false)
    while (mod(q, 8) in (1, 7)) != split
      q = next_prime(q)
    end
    push!(ps, q)
  end
  for p in ps, (P, _) in prime_decomposition(Ok, p)
    lQ = prime_decomposition(m, P)
    POL = ideal(OL, P.gen_one, OL(m(P.gen_two.elem_in_nf)))
    @test prod(Q^e for (Q, e) in lQ) == POL
    @test all(minimum(Q) == p for (Q, _) in lQ)
    t = [(divexact(degree(Q), degree(P)), e) for (Q, e) in lQ]
    @test sum(f*e for (f, e) in t) == 2
    @test sort(prime_decomposition_type(m, P)) == sort(t)
  end
end

Qx, x = QQ["x"]
f = x^2 - 2
K, a = number_field([f], "a")
O = order(K, [3*a[1]])
P = ZZ(7) * O + (O(3*a[1]) + 2) * O
@test minimum(P) == 7
@test norm(P) == 7

@test is_prime(P)
P = ZZ(5) * O + (O((3*a[1]))^2 + 2) * O
@test (@inferred norm(P)) == 5^2
@test (@inferred is_prime(P))
@test (@inferred minimum(P)) == 5

Qx, x = QQ["x"]
KK, aa = number_field(x^4 - 2*x^2 + 9, "a")
OK = maximal_order(KK)
@assert basis(OK) == [1, aa, 1//2*aa^2 + 1//2, 1//12*aa^3 + 1//4*aa^2 + 7//12*aa + 3//4]
bmat = matrix(ZZ, 4, 4, [3062080894710611593095893681253524719283529370074754326817842112259095266, 0, 0, 0, 2226206391202033181194975445109233654981588868319097648678658242539756242, 42119761475466602781011154, 0, 0, 2480886204347145855965895405611286703203844802620233651734473712254265826, 5012083264523823781687980, 18, 0, 1217443710347825388779640934405414891520873327569391386052802753448766412, 2506041632261911890843972, 0, 18])
A = ideal(OK, bmat)
lf = Hecke.factor_easy(A)
@test prod(x^y for (x, y) in lf) == A
@test Hecke.is_pairwise_coprime([x^y for (x, y) in lf])

Qx, x = QQ["x"]
K, a = number_field(x^2 - 2)
OK = maximal_order(K)
lp = prime_decomposition(OK, 2339986748637033487833953)
P1 = lp[1][1]
P2 = lp[2][1]
A = P1^2 * P2
lf = Hecke.factor_easy(A)
@test prod(x^y for (x, y) in lf) == A
@test Hecke.is_pairwise_coprime([x^y for (x, y) in lf])

@testset "factor_easy omits unit residuals" begin
  K, _ = quadratic_field(2, cached = false)
  O = maximal_order(K)
  p = next_prime(ZZ(10)^10)
  q = next_prime(p)
  I = ideal(O, p*q, O(1))
  lf = Hecke.factor_easy(I)
  @test isone(I)
  @test isempty(lf)
  @test prod(x^y for (x, y) in lf; init = 1*O) == I
end

# primary decomposition
K, a = quadratic_field(5)
O = equation_order(K)
I = prime_ideals_over(O, 11)[1]
PD = primary_decomposition(I)
@test prod(x[1] for x in PD) == I
@test all(x -> all(y -> y[2] === x[2] || x[2] + y[2] == 1*ZG, PD), PD)

I = 4 * O
PD = primary_decomposition(I)
@test prod(x[1] for x in PD) == I
@test all(x -> all(y -> y[2] === x[2] || x[2] + y[2] == 1*ZG, PD), PD)

# Non-maximal, locally maximal order
Qx, x = QQ["x"]
f = x^3 - x^2 + 1
K, a = number_field(f)
O = equation_order(K)
E = pmaximal_overorder(O, 23)
lp = prime_decomposition(E, 23)
@test length(lp) == 2

let
  # valuation at a prime ideal given by a basis, without two generators
  Qx, x = QQ[:x]
  K, a = number_field(x^8 + 6*x^4 + 1; cached = false)
  OK = maximal_order(K)
  P = ideal(OK, OK.([113, a + 70]))
  @test is_prime(P)
  @test valuation(a, P) == 0
  @test valuation(a + 70, P) == 1
  @test valuation(K(113), P) == 1
  @test valuation((a + 70)^3//113, P) == 2
end

@testset "Valuation at a basis-defined inert prime" begin
  # The norm-based valuation should preserve the ideal's basis presentation.
  K, a = cyclotomic_field(3)
  O = maximal_order(K)
  P = ideal(O, 2 * identity_matrix(ZZ, degree(K)))
  @test is_prime(P)
  @test !Hecke.has_2_elem(P)
  @test valuation(a, P) == 0
  @test !Hecke.has_2_elem(P)
end

let
  # valuation for large degree, inert prime
  K, a = cyclotomic_real_subfield(101, :a)
  P, = prime_ideals_over(maximal_order(K), 10007)
  @test valuation(gen(K), P) == 0
end

let
  Qx, x = QQ[:x]
  f = 8*x^3 + 4*x^2 - 1//3*x-1
  k, a = number_field(f; cached = false)
  ok = maximal_order(k)
  lp = prime_ideals_over(ok, 2)
  P = lp[1]
  @test divides(P^2, P)
end

let
  Qt, t = QQ[:t]
  k, = number_field(492800*t^12 - 1766400*t^10 + 2458020*t^8 - 1713167*t^6 + 614505*t^4 - 110400*t^2 + 7700; cached = false)
  Ok = maximal_order(k)
  lp = prime_decomposition(Ok, 2)
  @test length(lp) == 4
  @test issetequal([norm(x[1]) for x = lp], [2, 2, 4, 4])

end

@testset "Prime ideals" begin
  Qx, x = polynomial_ring(QQ, "x")

  @testset "Prime Decomposition" begin
    L = number_field(x^30-x^29+x^28-x^27+x^26+743*x^25-1363*x^24-3597*x^23-22009*x^22+458737*x^21+2608403*x^20+6374653*x^19-1890565*x^18-112632611*x^17-467834081*x^16-1365580319*x^15-1188283908*x^14+3831279180*x^13+28661663584*x^12+89106335984*x^11+226912479680*x^10+443487548480*x^9+719797891328*x^8+946994403328*x^7+1015828094976*x^6+878645952512*x^5+555353440256*x^4+124983967744*x^3+67515711488*x^2-5234491392*x+400505700352)[1]
    OL = maximal_order(L)
    @test length(prime_decomposition(OL, 2)) == 30
    Lns1 = number_field([x^2 - 2])[1]
    @test length(prime_decomposition(maximal_order(Lns1), 3)) == 1
    Lns, gLns = number_field([x^2-5, x^2-13])
    OLns = maximal_order(Lns)
    lP = prime_decomposition(OLns, 5)
    @test length(lP) == 1
  end

  @testset "Frobenius automorphism" begin
    K = number_field(x^2+1)[1]
    OK = maximal_order(K)
    lp = prime_decomposition(OK, 5)
    P = lp[1][1]
    @test Hecke.frobenius_automorphism(P) == id_hom(K)
    lp = prime_decomposition(OK, 7)
    P = lp[1][1]
    @test Hecke.frobenius_automorphism(P) != id_hom(K)
  end
end
