@testset "CM discriminants" begin

  # For an ordinary curve over F_q with trace t: t, d_K and v, where
  # t^2 - 4q = v^2 d_K and d_K is a fundamental discriminant. A discriminant
  # D of End(E) is u^2 d_K for a divisor u of v.
  function frobenius_data(E)
    t = trace_of_frobenius(E)
    d_pi = t^2 - 4 * order(base_field(E))
    d_K = Hecke.fundamental_discriminant(d_pi)
    return t, d_K, isqrt(divexact(d_pi, d_K))
  end

  # Whether D, a ZZRingElem, is u^2 d_K for a divisor u of v, so that its
  # order contains the Frobenius order.
  function contains_frobenius_order(E, D)
    t, d_K, v = frobenius_data(E)
    u2, r = divrem(D, d_K)
    return D isa ZZRingElem && is_zero(r) && is_square(u2) &&
           is_divisible_by(v, isqrt(u2))
  end

  # Whether, for every trace t and discriminant D found over F, the number of
  # j-invariants of ordinary curves of trace t with that D is h(D): the
  # curves of one trace with endomorphism ring O form h(O) isomorphism
  # classes (Waterhouse, Theorem 4.5), and ordinary curves of one trace with
  # the same j-invariant are isomorphic. j = 0 and 1728 are left out. False
  # also if no order of conductor above 1 occurs, so that the test is not
  # vacuous. The discriminants are computed with the given volcano bound.
  function class_counts_equal_class_numbers(F; volcano_bound = nothing)
    counts = Dict{Tuple{ZZRingElem, ZZRingElem}, Int}()
    for a in F
      (is_zero(a) || a == 1728) && continue
      E = elliptic_curve_from_j_invariant(a)
      is_supersingular(E) && continue
      for T in (E, quadratic_twist(E))
        D = Hecke._cm_discriminant(T; volcano_bound)
        contains_frobenius_order(T, D) || return false
        key = (trace_of_frobenius(T), D)
        counts[key] = get(counts, key, 0) + 1
      end
    end
    any(((_, D),) -> D != Hecke.fundamental_discriminant(D), keys(counts)) ||
      return false
    return all(c == length(Hecke.binary_quadratic_form_representatives(D;
                                 primitive = true))
               for ((_, D), c) in counts)
  end

  @testset "Small examples" begin
    # The examples of the docstring, over both prime field types, with
    # inferred return types.
    E = elliptic_curve_from_j_invariant(GF(107)(19))
    @test (@inferred cm_discriminant(E)) == -71
    @test contains_frobenius_order(E, ZZ(-71))
    E = elliptic_curve_from_j_invariant(Native.GF(107)(19))
    @test cm_discriminant(E) == -71
    E = elliptic_curve_from_j_invariant(QQ(54000))
    @test (@inferred cm_discriminant(E)) == -12
  end

  @testset "j-invariants 0 and 1728" begin
    # Ordinary curves with j = 0 and 1728 whose Frobenius order is not
    # maximal (v > 1), and the same j-invariants over QQ.
    E = elliptic_curve_from_j_invariant(GF(31)(0))
    @test frobenius_data(E)[3] > 1 && cm_discriminant(E) == -3
    E = elliptic_curve_from_j_invariant(GF(37)(1728))
    @test frobenius_data(E)[3] > 1 && cm_discriminant(E) == -4
    @test cm_discriminant(elliptic_curve_from_j_invariant(QQ(0))) == -3
    @test cm_discriminant(elliptic_curve_from_j_invariant(QQ(1728))) == -4
  end

  @testset "The field of 2 elements" begin
    # The two ordinary curves over F_2 up to isomorphism, j = 1 with traces 1
    # and -1, where t^2 - 8 = -7 and v = 1.
    for a in ([1, 0, 0, 0, 1], [1, 1, 0, 0, 1])
      E = elliptic_curve(GF(2), a)
      @test frobenius_data(E)[3] == 1 && cm_discriminant(E) == -7
    end
  end

  @testset "Base change" begin
    # Over F_(q^2) the Frobenius order is smaller (v grows), but the
    # endomorphism ring over an algebraic closure is the same.
    for (q, a, D) in ((71, [1, 0, 0, 17, 34], -275),
                      (3061, [1, 2296, 0, 175, 860], -252))
      E = elliptic_curve(GF(q), a)
      E2 = base_change(GF(q, 2), E)
      @test frobenius_data(E2)[3] > frobenius_data(E)[3]
      @test cm_discriminant(E2) == D
    end
  end

  @testset "Inputs without a result" begin
    # Supersingular curves over F_p, over F_(p^2) but not F_p, and in
    # characteristic 2 raise an error; other base fields have no method.
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(GF(103)(1728)))
    F = GF(101, 2)
    Fx, X = polynomial_ring(F, :X)
    ss = supersingular_polynomial(101)
    j = first(r for r in roots(map_coefficients(F, ss; parent = Fx))
              if r^101 != r)
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(j))
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve(GF(2, 3), [0, 0, 1, 0, 0]))
    @test_throws MethodError cm_discriminant(
      elliptic_curve(padic_field(7), [1, 2]))
  end

  @testset "Internal arguments" begin
    # Each internal argument at the boundary of its domain and just outside.
    E = elliptic_curve_from_j_invariant(GF(107)(19))
    @test Hecke._cm_discriminant(E; volcano_bound = 3) == -71
    @test_throws ArgumentError Hecke._cm_discriminant(E; volcano_bound = 2.9)
    @test_throws ArgumentError Hecke._cm_discriminant(E;
                                 smoothness_exponent = 0)
    @test_throws ArgumentError Hecke._cm_discriminant(E;
                                 max_nonzero_exponents = 0)
    @test_throws ArgumentError Hecke._cm_discriminant(E;
                                 exponent_bound_power = 1)
    @test_throws ArgumentError Hecke._cm_discriminant(E;
                                 smoothness_bound_growth = 1)
    @test_throws ArgumentError Hecke._cm_discriminant(E; max_rounds = 0)
    E = elliptic_curve_from_j_invariant(QQ(54000))
    @test Hecke._cm_discriminant(E; min_prime = 0) == -12
    @test_throws ArgumentError Hecke._cm_discriminant(E; min_prime = -1)
  end

  @testset "Class numbers of orders" begin
    # h(f^2 d_0) from h(d_0), against the number of reduced primitive forms.
    for d_0 in ZZ.([-3, -4, -7, -23, -40]), f in ZZ.(1:12)
      h_0 = length(Hecke.binary_quadratic_form_representatives(d_0;
                     primitive = true))
      @test Hecke._order_class_number(d_0, h_0, f) ==
            length(Hecke.binary_quadratic_form_representatives(f^2 * d_0;
                     primitive = true))
    end
  end

  @testset "Levels on volcanoes" begin
    # Curves of known endomorphism ring (roots of H_(u^2 d_K) mod q) at
    # levels 0, 1 and 2 on their 2-, 3- and 5-volcanoes, with the default
    # volcano bound and with the bound 3, where 5^2 divides v and 5 is above
    # the bound.
    for (q, a, D) in (
        (3061, [1, 0, 0, 27, 766], -7), (3061, [1, 2296, 0, 1823, 2312], -28),
        (3061, [1, 2296, 0, 1779, 609], -112),
        (3061, [1, 2296, 0, 1064, 2780], -63),
        (3061, [1, 2296, 0, 175, 860], -252),
        (3061, [1, 0, 0, 298, 2219], -1008),
        (1093, [1, 820, 0, 109, 674], -11), (1093, [1, 820, 0, 205, 315], -99),
        (1093, [1, 0, 0, 812, 144], -891),
        (3389, [1, 0, 0, 3058, 2156], -19),
        (3389, [1, 2542, 0, 887, 3250], -475),
        (3389, [1, 2542, 0, 2752, 906], -11875))
      E = elliptic_curve(GF(q), a)
      @test cm_discriminant(E) == D
      @test Hecke._cm_discriminant(E; volcano_bound = 3) == D
    end
  end

  @testset "The default volcano bound" begin
    # Over F_2258519 the value of Corollary 7 is 6, and v = 7: by default 7 is
    # handled by its volcano, so one round of FindRelation is never needed;
    # with the bound 6 it goes to FindRelation, which fails in one round.
    E = elliptic_curve(GF(2258519), [1, 0, 0, 1056913, 844935])
    @test Hecke._cm_discriminant(E; max_rounds = 1) == -9002035
    @test contains_frobenius_order(E, ZZ(-9002035))
    @test_throws ArgumentError Hecke._cm_discriminant(E; volcano_bound = 6,
                                                      max_rounds = 1)
  end

  @testset "Single-prime relations" begin
    # A conductor prime above the volcano bound (lowered to 3) whose class
    # group cl(D1) is too small for FindRelation: over F_71 with v = 5,
    # d_K = -11 (u = 1 and 5), and over F_19 with v = 5, d_K = -3 (u = 5);
    # the relation found.
    for (E, D) in ((elliptic_curve(GF(71), [1, 37, 0, 65, 58]), -11),
                   (elliptic_curve(GF(71), [1, 0, 0, 17, 34]), -275),
                   (elliptic_curve_from_j_invariant(GF(19)(4)), -75))
      @test Hecke._cm_discriminant(E; volcano_bound = 3) == D
      @test cm_discriminant(E) == D
    end
    R, count1 = Hecke._single_prime_separating_relation(ZZ(-11), ZZ(-275),
                  ZZ(-11), ZZ(5), ZZ(71), ZZ(5))
    @test length(R) == 1 && R[1][2] == 1 && count1 == 2
    @test Hecke._relation_count_in_class_group(R, ZZ(-11)) == 2
    @test Hecke._relation_count_in_class_group(R, ZZ(-275)) == 0
  end

  @testset "Smooth relations" begin
    # FindRelation at the conductor prime 5 (the volcano bound lowered to 3)
    # against FindLevel, for curves over F_2258519 with v = 5, d_K = -1123
    # and u = 1, 5; with two seeds; the relation found separates the class
    # groups, also for d_K = -824 at 7 with a seed whose first relation
    # holds equally in both; one round only cannot succeed (an empty factor
    # base), so the search stops with its error.
    for (a, D) in (([1, 0, 0, 1023149, 342104], -1123),
                   ([1, 0, 0, 1749041, 1867947], -28075))
      E = elliptic_curve(GF(2258519), a)
      @test cm_discriminant(E) == D
      for seed in (1, 2)
        @test Hecke._cm_discriminant(E; volcano_bound = 3,
                                     rng = Random.Xoshiro(seed)) == D
      end
      @test_throws ArgumentError Hecke._cm_discriminant(E; volcano_bound = 3,
                                                        max_rounds = 1)
    end
    D1, D2 = ZZ(-1123), ZZ(-28075)
    R, count1 = Hecke._separating_relation(D1, D2, D1, ZZ(5), ZZ(2258519),
                  ZZ(5), 1 / sqrt(6), 3, 1.6, 1.5, 18, Random.Xoshiro(1))
    @test count1 == Hecke._relation_count_in_class_group(R, D1)
    @test count1 > Hecke._relation_count_in_class_group(R, D2)
    D1, D2 = ZZ(-824), ZZ(-40376)
    R, count1 = Hecke._separating_relation(D1, D2, D1, ZZ(7), ZZ(2258519),
                  ZZ(7), 1 / sqrt(6), 3, 1.6, 1.5, 18, Random.Xoshiro(4))
    @test count1 > Hecke._relation_count_in_class_group(R, D2)
  end

  @testset "Isogeny walks" begin
    # Walks on isogeny cycles of known length. For D = -131, h(D) = 5, the
    # class of a prime above 5 or 7 has order 5: the walk visits each root of
    # H_D once and closes after 5 steps; the other first step gives the reverse
    # walk. For D = -35, h(D) = 2, the class of the prime above 3 has order 2,
    # and the walk goes back and forth. 4p = t^2 + 131 with t prime to 35, so
    # that 5 and 7 do not divide the conductor of Z[pi] over F_(p^2) either.
    Zx, _ = polynomial_ring(ZZ, :x)
    p, q = 270953, 1901
    for (D, F) in ((-131, Native.GF(p)), (-131, GF(p)), (-131, GF(p, 2)),
                   (-35, Native.GF(q)), (-35, GF(q)))
      Fx, _ = polynomial_ring(F, :X)
      js = roots(map_coefficients(F, hilbert_class_polynomial(D, Zx);
                                  parent = Fx))
      h = length(js)
      for ell in (D == -131 ? (5, 7) : (3,))
        T = Hecke._modular_polynomial_table(F, ell)
        j0 = js[1]
        a, b = Hecke._isogenous_j_invariants(Fx, T, j0)
        w = @inferred Hecke._walk_isogeny_cycle(Fx, T, j0, a, h + 2)
        @test length(w) == h + 3 && w[1:2] == [j0, a]
        @test Set(w[1:h]) == Set(js) && w[(h + 1):end] == w[1:3]
        @test all(iszero(Hecke._modular_polynomial_at(Fx, T, w[i])(w[i + 1]))
                  for i in 1:(h + 2))
        @test Hecke._walk_isogeny_cycle(Fx, T, j0, a, 1) == [j0, a]
        @test Hecke._walk_isogeny_cycle(Fx, T, j0, b, h) ==
              reverse(w[1:(h + 1)])
      end
    end
    # the relations of 5 and 7 counted by walks and in the class group
    F = Native.GF(p)
    Fx, _ = polynomial_ring(F, :X)
    H = map_coefficients(F, hilbert_class_polynomial(-131, Zx); parent = Fx)
    tables = Dict(ell => Hecke._modular_polynomial_table(F, ell)
                  for ell in (5, 7))
    for j in roots(H), e in 1:5, f in 1:5
      R = [(5, e), (7, f)]
      @test Hecke._relation_count_by_walks(Fx, tables, j, R) ==
            Hecke._relation_count_in_class_group(R, ZZ(-131))
    end
  end

  @testset "Isomorphism classes of each endomorphism ring" begin
    # The class numbers counted over prime fields, a field not prime, and
    # characteristics 2 and 3, with the default volcano bound; over the prime
    # fields also with the bound 3, so that the conductor primes from 5 on
    # go through FindRelation.
    for F in (GF(101), GF(211), GF(11, 2), GF(2, 7), GF(3, 5))
      @test class_counts_equal_class_numbers(F)
    end
    for F in (GF(101), GF(211))
      @test class_counts_equal_class_numbers(F; volcano_bound = 3)
    end
  end

  @testset "Number fields" begin
    # The 13 rational CM j-invariants, as roots of the Hilbert class
    # polynomials of the 13 discriminants of class number one; j-invariants
    # without CM: 1, 1/2, 54000/7 (whose numerator is a CM j-invariant) and
    # 54000 + 6449 * 6451 (which agrees with 54000 at the first primes of the
    # search, so that only the comparison with H_D rejects it); a root of
    # H_(-23) over each kind of number field, and a rational CM j-invariant in
    # a relative field; H_(-23) + 1, which is not a Hilbert class polynomial;
    # the internal argument.
    Zx, x = polynomial_ring(ZZ, :x)
    for D in (-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163)
      j = -coeff(hilbert_class_polynomial(D, Zx), 0)
      @test cm_discriminant(elliptic_curve_from_j_invariant(QQ(j))) == D
    end
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(QQ(1)))
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(QQ(1, 2)))
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(QQ(54000, 7)))
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(QQ(54000 + 6449 * 6451)))

    H = hilbert_class_polynomial(-23, Zx)
    Qx, y = polynomial_ring(QQ, :y)
    K, a = number_field(map_coefficients(QQ, H; parent = Qx))
    k, _ = quadratic_field(5)
    kz, z = polynomial_ring(k, :z)
    L, b = number_field(map_coefficients(k, H; parent = kz))
    N, (c, _) = number_field([map_coefficients(QQ, H; parent = Qx), y^2 - 5])
    Q, _ = rationals_as_number_field()
    for j in (a, b, c)
      @test cm_discriminant(elliptic_curve_from_j_invariant(j)) == -23
    end
    @test cm_discriminant(elliptic_curve_from_j_invariant(Q(54000))) == -12
    @test cm_discriminant(elliptic_curve_from_j_invariant(L(54000))) == -12
    K1, a1 = number_field(map_coefficients(QQ, H + 1; parent = Qx))
    @test_throws ArgumentError cm_discriminant(
      elliptic_curve_from_j_invariant(a1))

    E = elliptic_curve_from_j_invariant(a)
    @test Hecke._cm_discriminant(E; min_prime = 0) == -23
  end

  @testset "Conductors from the class number" begin
    # Step 8 of Algorithm 2 when several conductors have the right class
    # number: over F_6451, v = 42 and h(-7) = h(-28) = 1 (j = -3375 and
    # 16581375); over F_31 with j = 0, v = 6 and three conductors of class
    # number 1, j = 0 lying on every surface.
    F = Native.GF(6451)
    E = elliptic_curve_from_j_invariant(F(-3375))
    @test frobenius_data(E)[3] == 42
    @test Hecke._cm_discriminant_from_class_number(E, 1) == -7
    E = elliptic_curve_from_j_invariant(F(16581375))
    @test Hecke._cm_discriminant_from_class_number(E, 1) == -28
    E = elliptic_curve_from_j_invariant(Native.GF(31)(0))
    @test frobenius_data(E)[3] == 6
    @test Hecke._cm_discriminant_from_class_number(E, 1) == -3
  end

  @testset "Conductor primes above the database" begin
    # The conductor prime 61 by its volcano, with Phi_61 computed modulo the
    # characteristic: curves over F_7451 with v = 61, d_K = -8, u = 1 and 61.
    for (a, D) in (([1, 0, 0, 1877, 1087], -8), ([1, 0, 0, 3291, 3196], -29768))
      E = elliptic_curve(GF(7451), a)
      @test Hecke._cm_discriminant(E; volcano_bound = 61) == D
    end
  end

  @testset "Fields above 2^64" begin
    # p = s^2 + 7 > 2^64, so that t^2 - 4p = -28 for t = 2s: the curves with
    # j = -3375 and 16581375 have u = 1 and 2.
    p = ZZ(18446744125249159211)
    for (j, D) in ((-3375, -7), (16581375, -28))
      E = elliptic_curve_from_j_invariant(GF(p)(j))
      @test frobenius_data(E)[3] == 2
      @test cm_discriminant(E) == D
    end
  end

  @testset "Limits of machine integers" begin
    # The primes of Algorithm 2 stop where 4p passes typemax(Int), and a
    # conductor prime above typemax(Int) has no modular polynomial.
    E = elliptic_curve_from_j_invariant(QQ(54000))
    @test_throws ArgumentError Hecke._cm_discriminant(E;
                                 min_prime = div(typemax(Int), 4) + 1)
    table_for = Hecke._modular_polynomial_table_for_conductor_prime
    @test_throws ArgumentError table_for(GF(7), next_prime(ZZ(2)^64),
                                         Dict{Int, FqMatrix}())
  end

  @testset "Error messages" begin
    # The text of each error that an input reaches at an affordable cost.
    @test_throws "E must be ordinary" cm_discriminant(
      elliptic_curve_from_j_invariant(GF(103)(1728)))
    Qx, x = polynomial_ring(QQ, :x)
    K, a = number_field(map_coefficients(QQ,
             hilbert_class_polynomial(-23, polynomial_ring(ZZ, :y)[1]) + 1;
             parent = Qx))
    for j in (QQ(1, 2), a, QQ(1), QQ(54000 + 6449 * 6451))
      @test_throws "E has no CM" cm_discriminant(
        elliptic_curve_from_j_invariant(j))
    end
    E = elliptic_curve(GF(2258519), [1, 0, 0, 1023149, 342104])
    @test_throws("The relation search for the conductor prime 5 reached " *
                 "its limit of 1 rounds",
                 Hecke._cm_discriminant(E; volcano_bound = 3, max_rounds = 1))
    E = elliptic_curve_from_j_invariant(QQ(54000))
    @test_throws("No suitable prime p with 4p <= typemax(Int) was found",
                 Hecke._cm_discriminant(E;
                   min_prime = div(typemax(Int), 4) + 1))
    p = next_prime(ZZ(2)^64)
    @test_throws("The conductor prime $p needs the classical modular " *
                 "polynomial of level $p, above typemax(Int)",
                 Hecke._modular_polynomial_table_for_conductor_prime(GF(7), p,
                   Dict{Int, FqMatrix}()))
  end
end
