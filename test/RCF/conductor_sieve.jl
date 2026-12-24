@testset "RCF" begin

  @testset "Missing tame conductors" begin
    O = maximal_order(cyclotomic_field(15)[1])
    @test Hecke.tame_conductors_degree_2(O, ZZ(24)) == [(1, ZZ(1))]
    @test Hecke.tame_conductors_degree_2(O, ZZ(25)) == [(1, ZZ(1)), (5, ZZ(25))]

    # The old cutoff missed an actual quadratic extension with conductor norm 49.
    k, = quadratic_field(5)
    l, = cyclotomic_real_subfield(7)
    K, = compositum(k, l)
    bound = 49*abs(discriminant(maximal_order(K)))^2
    fields = Hecke.abelian_normal_extensions(K, [2], bound)
    @test length(fields) == 1
    @test norm(conductor(only(fields))[1]) == 49

    # Check norms using ideal arithmetic.
    for K in (quadratic_field(21)[1], cyclotomic_field(15)[1])
      O = maximal_order(K)
      candidates = [(m, norm(radical(m*O))) for m in 1:2:200 if is_squarefree(ZZ(m))]
      for bound in (1, 24, 25, 80, 81, 200)
        expected = [(m, n) for (m, n) in candidates if n <= bound]
        @test sort!(Hecke.tame_conductors_degree_2(O, ZZ(bound))) == expected
      end
    end
  end

  @testset "Tame choices at primes dividing the degree" begin
    # The tame C6 field of conductor 21 has discriminant -64827 and
    # ramification index 2 at 3. Q(zeta_21) has group C2 x C6 and also
    # needs the tame choice at 3 to complete the conductor from prime 7.
    O = maximal_order(rationals_as_number_field()[1])
    for (bound, expected) in ((64826, [-16807]), (64827, [-64827, -16807]))
      fields = abelian_extensions(QQ, [6], ZZ(bound); tame = true)
      number_fields = [number_field(AbsSimpleNumField, C) for C in fields]
      discs = [discriminant(maximal_order(K)) for K in number_fields]
      @test sort!(discs) == expected
      @test all(K -> signature(K) == (0, 3), number_fields)
    end
    for bound in (0, 1)
      @test isempty(abelian_extensions(QQ, [6], ZZ(bound); tame = true))
    end
    bound = ZZ(3)^6 * ZZ(7)^10
    fields = abelian_extensions(QQ, [2, 6], bound; tame = true)
    @test length(fields) == 1
    K = number_field(AbsSimpleNumField, only(fields))
    @test discriminant(maximal_order(K)) == bound
    @test is_isomorphic(K, cyclotomic_field(21)[1])
    @test isempty(abelian_extensions(QQ, [2, 6], bound - 1; tame = true))
    for allowed in (ZZ.([3, 7]), ZZ.([7]), ZZ.([3]))
      conds = Hecke.conductorsQQ(O, [6], ZZ(64827), true;
                                 unramified_outside = allowed)
      @test (21 in conds) == (3 in allowed && 7 in allowed)
      @test all(c -> is_squarefree(ZZ(c)), conds)
    end
    @test sort!(Hecke.conductorsQQ(O, [3], ZZ(1000), true)) ==
          [7, 13, 19, 31]
  end

  @testset "Tame normal extensions" begin
    # Over Q(sqrt(-31)), the unramified cubic extension times K(sqrt(-3))
    # is tame, with conductor (3) and relative discriminant norm 729.
    # Also test relative tameness over a wildly ramified base, and the
    # radical norms at the already ramified primes 2 and 3 of Q(zeta_12).
    K, = quadratic_field(-31)
    O = maximal_order(K)
    bound = ZZ(31)^6 * ZZ(729)
    fields = abelian_normal_extensions(K, [6], bound; tame = true)
    @test length(fields) == 1
    @test norm(conductor(only(fields))[1]) == 9
    @test norm(discriminant(only(fields))) == 729
    @test isempty(abelian_normal_extensions(K, [6], bound - 1; tame = true))
    @test isempty(Hecke.conductors(O, [6], ZZ(0), true))
    for gtype in ([2], [3], [6])
      @test isempty(abelian_normal_extensions(K, gtype, ZZ(0); tame = true))
    end
    for allowed in (ZZ.([3]), ZZ.([7]))
      conds = Hecke.conductors(O, [6], ZZ(729), true;
                              unramified_outside = allowed)
      @test any(c -> c[1] == 3 && isempty(c[2]), conds) == (3 in allowed)
      @test all(c -> isempty(c[2]), conds)
    end
    fields = abelian_normal_extensions(K, [3], ZZ(31)^3; tame = true)
    @test norm(conductor(only(fields))[1]) == 1
    @test isempty(abelian_normal_extensions(K, [3], ZZ(31)^3 - 1; tame = true))

    K, = cyclotomic_real_subfield(9)
    fields = abelian_normal_extensions(K, [2], ZZ(19683); tame = true)
    @test length(fields) == 1
    @test norm(conductor(only(fields))[1]) == 3
    @test discriminant(only(fields), QQ) == -19683
    @test isempty(abelian_normal_extensions(K, [2], ZZ(19682); tame = true))

    O = maximal_order(cyclotomic_field(12)[1])
    for (gtype, m, weight) in (([6], 2, 256), ([6], 3, 729),
                               ([6], 6, 186624), ([2, 6], 2, 65536),
                               ([2, 6], 3, 531441))
      conds = Hecke.conductors(O, gtype, ZZ(weight), true)
      @test count(c -> c[1] == m && isempty(c[2]), conds) == 1
      @test all(c -> isempty(c[2]), conds)
      @test !any(c -> c[1] == m && isempty(c[2]),
                 Hecke.conductors(O, gtype, ZZ(weight - 1), true))
    end
  end

  @testset "Tame primes dividing the extension degree" begin
    # The compositum of Q(sqrt(-3)) and the real cubic subfield of Q(zeta_7)
    # is cyclic sextic, with conductor 21 and discriminant -64827 = -3^3*7^4.
    # Its ramification index at 3 is 2: tame ramification at a prime dividing
    # the degree. The old sieve missed this conductor.
    # Also check that disjoint tame and wild local factors can be combined.
    K, = rationals_as_number_field()
    O = maximal_order(K)
    P = prime_decomposition(O, 3)[1][1]
    Q = prime_decomposition(O, 7)[1][1]
    target = Dict(P => 1, Q => 1)
    bound = ZZ(64827)
    conds = Hecke.conductors_generic(O, [6], bound)
    @test count(==(target), conds) == 1
    @test count(==(Dict(P => 2)), conds) == 1
    @test length(conds) == length(Set(conds))
    mixed = Dict(prime_decomposition(O, 2)[1][1] => 2, Q => 1)
    mixed_bound = ZZ(4)^3 * ZZ(7)^4
    @test mixed in Hecke.conductors_generic(O, [6], mixed_bound)
    fields = abelian_extensions(K, [6], bound)
    field = only(filter(C -> norm(conductor(C)[1]) == 21, fields))
    @test abs(discriminant(field, QQ)) == bound
    @test all(C -> norm(conductor(C)[1]) != 21,
              abelian_extensions(K, [6], bound - 1))

    K, = quadratic_field(-31)
    O = maximal_order(K)
    P = prime_decomposition(O, 3)[1][1]
    target = Dict(P => 1)
    bound = abs(discriminant(O))^6 * ZZ(729)
    @test count(==(target), Hecke.conductors_generic(O, [6], bound)) == 1
    @test !(target in Hecke.conductors_generic(O, [6], bound - 1))
    fields = abelian_extensions(K, [6], bound)
    field = only(filter(C -> norm(conductor(C)[1]) == 9, fields))
    @test norm(discriminant(field)) == 729
  end

  @testset "Wild normal extensions" begin
    # Q(zeta_8) over Q(i) is wild at 2 and has absolute discriminant 256.
    K, = quadratic_field(-1)
    O = maximal_order(K)
    P = only(prime_decomposition(O, 2))[1]
    fields = abelian_normal_extensions(K, [2], ZZ(256))
    @test sort!([discriminant(C, QQ) for C in fields]) == [144, 256]
    C = only(filter(C -> discriminant(C, QQ) == 256, fields))
    @test conductor(C)[1] == P^4
    for fields in (abelian_normal_extensions(K, [2], ZZ(255)),
                   abelian_normal_extensions(K, [2], ZZ(256); tame = true))
      @test [discriminant(C, QQ) for C in fields] == [144]
    end
  end

  @testset "Cyclic sextic discriminants" begin
    # Complete LMFDB list of C6 fields over Q with absolute discriminant <= 10^6.
    # https://www.lmfdb.org/NumberField/?galois_group=6T1
    # Completeness: https://www.lmfdb.org/NumberField/Completeness
    K, = rationals_as_number_field()
    fields = abelian_extensions(K, [6], ZZ(10)^6)
    expected = ZZRingElem[
      -771147, -419904, -153664, -64827, -19683, -16807,
      300125, 371293, 453789, 820125,
    ]
    @test sort!([ZZ(discriminant(C, QQ)) for C in fields]) == expected
  end

  @testset "Tame conductor iterator of exponent 2" begin
    fields = [rationals_as_number_field()[1], quadratic_field(-1)[1],
              quadratic_field(5)[1], quadratic_field(21)[1],
              quadratic_field(105)[1], cyclotomic_field(5)[1],
              cyclotomic_field(15)[1]]
    for K in fields
      O = maximal_order(K)
      @test isempty(collect(Hecke.tame_conductors_degree_2_iterator(O, 0)))
      @test_throws ArgumentError Hecke.tame_conductors_degree_2_iterator(O, -1)
      for bound in (1, 4, 5, 9, 25, 100, 1000)
        it = Hecke.tame_conductors_degree_2_iterator(O, bound)
        @test eltype(it) == Tuple{Int, ZZRingElem}
        @test Base.IteratorSize(typeof(it)) == Base.SizeUnknown()
        expected = sort!(Hecke.tame_conductors_degree_2(O, ZZ(bound)))
        @test sort!(collect(it)) == expected
        @test sort!(collect(it)) == expected
      end
    end

    for K in (quadratic_field(21)[1], cyclotomic_field(15)[1])
      O = maximal_order(K)
      for bound in (1, 24, 25, 80, 81, 200)
        for allowed in (Int[], [2], [3, 5, 7, 11], [7, 11])
          expected = sort!(Hecke.tame_conductors_degree_2(O, ZZ(bound);
                                                       unramified_outside = ZZ.(allowed)))
          it = Hecke.tame_conductors_degree_2_iterator(O, bound;
                                                      unramified_outside = allowed)
          @inferred Nothing iterate(it)
          @test sort!(collect(it)) == expected
        end
      end
    end

    O = maximal_order(fields[1])
    expected = Hecke.tame_conductors_degree_2(O, ZZ(30))
    for T in (Int, Int32, UInt, BigInt, ZZRingElem)
      it = Hecke.tame_conductors_degree_2_iterator(O, T(30))
      @inferred Nothing iterate(it)
      @test collect(it) == expected
      for S in (Int, Int32, UInt, BigInt, ZZRingElem)
        it = Hecke.tame_conductors_degree_2_iterator(O, T(30);
                                                    unramified_outside = S.([3, 5]))
        @inferred Nothing iterate(it)
        @test sort!(collect(it)) == [(m, ZZ(m)) for m in (1, 3, 5, 15)]
      end
    end
    it = Hecke.tame_conductors_degree_2_iterator(O, ZZ(30);
                                                unramified_outside = view([3, 5, 7], 1:2))
    @inferred Nothing iterate(it)
    @test sort!(collect(it)) == [(m, ZZ(m)) for m in (1, 3, 5, 15)]
    @test isempty(collect(Hecke.tame_conductors_degree_2_iterator(O, big(0))))
    @test_throws ArgumentError Hecke.tame_conductors_degree_2_iterator(O, big(-1))

    O5 = maximal_order(fields[3])
    it = Hecke.tame_conductors_degree_2_iterator(O5, big(typemax(Int)) + 1)
    @test first(it) == (1, ZZ(1))

    # Taking the first few values must not enumerate the whole range.
    it = Hecke.tame_conductors_degree_2_iterator(O, typemax(Int))
    values = [1, 3, 5, 7, 11, 13, 15, 17, 19, 21]
    @test collect(Iterators.take(it, 10)) == [(m, ZZ(m)) for m in values]
  end

  @testset "Tame conductor iterator" begin
    # Check prime support and weights independently using ideal arithmetic.
    fields = [rationals_as_number_field()[1], quadratic_field(5)[1],
              quadratic_field(21)[1], cyclotomic_field(15)[1]]
    for K in fields, n in (2, 3, 4, 6, 8, 9, 12)
      O = maximal_order(K)
      p = minimum(prime_divisors(n))
      e = (p - 1)*divexact(n, p)
      candidates = Tuple{Int, ZZRingElem}[]
      for m in 1:100
        if !is_squarefree(ZZ(m)) || !isone(gcd(m, n))
          continue
        end
        support = prime_divisors(m)
        if all(p -> !is_coprime(norm(prime_decomposition(O, p)[1][1]) - 1,
                               ZZ(n)), support)
          push!(candidates, (m, norm(radical(m*O))^e))
        end
      end
      for b in (0, 1, 4, 7, 16, 24, 25, 80, 81, 100)
        bound = ZZ(b)^e
        for allowed in (Int[], [2], [3, 5, 7, 11], [7])
          expected = [(m, w) for (m, w) in candidates if w <= bound &&
                      (isempty(allowed) || all(p -> p in allowed,
                                              prime_divisors(m)))]
          it = Hecke.conductors_tame_iterator(O, n, bound;
                                              unramified_outside = allowed)
          @inferred Nothing iterate(it)
          @test sort!(collect(it)) == expected
          if isempty(allowed) && b > 0
            @test sort!(Hecke.conductors_tame(O, n, bound)) == expected
          end
        end
      end
    end

    O = maximal_order(fields[1])
    for T in (Int, Int32, UInt, BigInt, ZZRingElem)
      it = Hecke.conductors_tame_iterator(O, 3, T(1000);
                                          unramified_outside = T.([7]))
      @inferred Nothing iterate(it)
      @test eltype(it) == Tuple{Int, ZZRingElem}
      @test Base.IteratorSize(typeof(it)) == Base.SizeUnknown()
      @test collect(it) == [(1, ZZ(1)), (7, ZZ(49))]
      @test collect(it) == [(1, ZZ(1)), (7, ZZ(49))]
    end
    it = Hecke.conductors_tame_iterator(O, 3, 1000;
                                        unramified_outside = view([3, 7], 2:2))
    @inferred Nothing iterate(it)
    @test collect(it) == [(1, ZZ(1)), (7, ZZ(49))]
    @test collect(Hecke.conductors_tame_iterator(O, 3, 48;
                                                unramified_outside = [7])) ==
          [(1, ZZ(1))]

    O5 = maximal_order(fields[2])
    @test collect(Hecke.conductors_tame_iterator(O5, 3, 16;
                                                unramified_outside = [2])) ==
          [(1, ZZ(1)), (2, ZZ(16))]
    candidates = collect(Hecke.conductors_tame_iterator(O5, 3, ZZ(100)^4))
    @test (17, ZZ(17)^4) in candidates
    @test all(c -> c[1] != 11, candidates)
    @test sort!(candidates) == sort!(Hecke.conductors_tame(O5, 3, ZZ(100)^4))
    bound = ZZ(70000)^2
    @test sort!(collect(Hecke.conductors_tame_iterator(O, 3, bound))) ==
          sort!(Hecke.conductors_tame(O, 3, bound))
    for n in (-1, 0, 1)
      @test_throws ArgumentError Hecke.conductors_tame_iterator(O, n, 100)
    end
    @test_throws ArgumentError Hecke.conductors_tame_iterator(O, 3, -1)
    @test_throws ArgumentError Hecke.conductors_tame_iterator(O, 3, 100;
                                                            unramified_outside = [4])
    @test_throws ArgumentError Hecke.conductors_tame_iterator(O, 3,
                                                            (ZZ(typemax(Int)) + 1)^2)

    it = Hecke.conductors_tame_iterator(O, 3, ZZ(typemax(Int))^2)
    values = [1, 7, 13, 19, 31, 37, 43, 61, 67, 73]
    @test collect(Iterators.take(it, 10)) == [(m, ZZ(m)^2) for m in values]
  end

  @testset "Tame conductor weight bounds" begin
    # The degree times the weight exponent can overflow even for a unit bound.
    O = maximal_order(cyclotomic_field(5)[1])
    n = prevpow(2, typemax(Int))
    @test isempty(Hecke.conductors_tame_iterator(O, n, 0))
    for bound in (1, 100)
      @test collect(Hecke.conductors_tame_iterator(O, n, bound)) == [(1, ZZ(1))]
    end
    O5 = maximal_order(quadratic_field(5)[1])
    @test collect(Hecke.conductors_tame_iterator(O5, 2^26, 100)) == [(1, ZZ(1))]

    # The ramified prime 5 has radical norm 5 and weight 5^4 for exponent 8.
    @test collect(Hecke.conductors_tame_iterator(O, 8, 624)) == [(1, ZZ(1))]
    @test collect(Hecke.conductors_tame_iterator(O, 8, 625)) ==
          [(1, ZZ(1)), (5, ZZ(625))]
  end

  @testset "Normal conductor iterator" begin
    # Compare candidate sets and check local choices at their weight bounds.
    fields = [rationals_as_number_field()[1], quadratic_field(5)[1],
              cyclotomic_field(12)[1]]
    for K in fields, a in ([2], [3], [4], [6], [2, 6]),
        bound in (1, 64, 1000, 10000), tame in (false, true)
      O = maximal_order(K)
      expected = Hecke.conductors(O, a, ZZ(bound), tame)
      values = collect(Hecke.conductors_iterator(O, a, bound, tame))
      @test Set(values) == Set(expected)
      @test length(values) == length(expected)
    end

    Q = maximal_order(fields[1])
    for a in (Int[], [1], [0, 2], [-2, 2], [1, 2], [2, 3], [6, 2],
              [typemax(Int), typemax(Int)])
      @test_throws ArgumentError Hecke.conductors_iterator(Q, a, 1)
    end
    P3 = only(prime_decomposition(Q, 3))[1]
    @test isempty(Hecke.conductors_iterator(Q, [3], 0))
    @test (1, Dict(P3 => 2)) in Hecke.conductors_iterator(Q, [3], 81)
    @test !((1, Dict(P3 => 2)) in Hecke.conductors_iterator(Q, [3], 80))
    P2 = only(prime_decomposition(Q, 2))[1]
    @test (1, Dict(P2 => 4)) in Hecke.conductors_iterator(Q, [4], 256)
    @test !((1, Dict(P2 => 4)) in Hecke.conductors_iterator(Q, [4], 255))

    # Both primes ramify wildly, and 3 also admits tame inertia.
    target = (3, Dict(P2 => 2, P3 => 2))
    bound = ZZ(2)^6 * ZZ(3)^8
    @test count(==(target), Hecke.conductors_iterator(Q, [6], bound)) == 1
    @test !(target in Hecke.conductors_iterator(Q, [6], bound - 1))

    O = maximal_order(fields[2])
    P = only(prime_decomposition(O, 2))[1]
    target = (14, Dict(P => 2))
    bound = ZZ(4)^6 * ZZ(7)^6
    for allowed in ([2, 7], [2], [7])
      values = collect(Hecke.conductors_iterator(O, [6], bound;
                                                unramified_outside = allowed))
      @test (target in values) == (length(allowed) == 2)
      @test all(c -> all(p -> p in allowed, prime_divisors(c[1])) &&
                     all(P -> minimum(P) in allowed, keys(c[2])), values)
    end
    @test !(target in Hecke.conductors_iterator(O, [6], bound - 1))
    @test !(target in Hecke.conductors_iterator(O, [6], bound, true))

    # Preserve the weight used by the eager merge for noncyclic groups.
    bound = ZZ(5)^3 * ZZ(9)^6
    target = (15, Dict{Hecke.AbsSimpleNumFieldOrderIdeal, Int}())
    @test target in Hecke.conductors_iterator(O, [2, 6], bound, true)
    @test !(target in Hecke.conductors_iterator(O, [2, 6], bound - 1, true))

    O = maximal_order(quadratic_field(17)[1])
    it = Hecke.conductors_iterator(O, [2], 16)
    _, s = iterate(it)
    _, t = iterate(it)
    x, s = iterate(it, s)
    y, t = iterate(it, t)
    @test x == y == (1, Dict(P => 2 for (P, _) in prime_decomposition(O, 2)))
    empty!(x[2])
    @test length(y[2]) == 2
    @test iterate(it, s)[1] == iterate(it, t)[1]
    @test first(Hecke.conductors_iterator(O, [2], typemax(Int))) == (1, empty(y[2]))
  end

  @testset "abelian extensions && related examples" begin

    Qx, x = polynomial_ring(QQ, "x")
    K, a = number_field(x - 1, "a")
    l = Hecke.abelian_normal_extensions(K, Int[2,2], ZZRingElem(10)^4)
    @test length(l)==47
    l1 = collect(Hecke.C22_extensions(10^4))
    @test length(l1)==47

    @test length(abelian_extensions(QQ, [3], ZZRingElem(10)^3)) == 5
    @test length(abelian_extensions(K, [3], ZZRingElem(10)^3)) == 5

    @test length(abelian_extensions(QQ, [3], ZZRingElem(10)^8)) == 1592
    @test length(abelian_extensions(K, [3], ZZRingElem(10)^8)) == 1592

    K, a = number_field(x^2+1, "a")
    auts = small_generating_set(automorphism_list(K, copy = false))
    l = Hecke.abelian_normal_extensions(K, Int[2], ZZRingElem(10)^5)
    @test length(l) == 41
    l1 = typeof(l[1])[x for x in l if abs(discriminant(x, QQ)) < 5*10^3]
    lnn = Hecke.abelian_extensions(K, Int[2], 5*ZZRingElem(10)^3)
    ln = typeof(l[1])[x for x in lnn if is_normal(x)]
    @test length(ln) == length(l1)
    for x in l[1:5]
      L = number_field(x)
      autsL = Hecke.absolute_automorphism_group(x, auts)
      K, autos = Hecke._relative_to_absolute(L, autsL)
      @test length(autos)==2
      y = small_generating_set(closure(autos, *))
      @test length(y)==1 || length(y)==2
      if length(y) == 2
        @test y[1]*y[2] == y[2]*y[1]
      else
        @test y[1]^2 != id_hom(K)
      end
    end
  end

  @testset "Tame conductor prime restrictions" begin
    O = maximal_order(rationals_as_number_field()[1])
    @test sort!(Hecke.tame_conductors_degree_2(O, ZZ(200);
                                            unramified_outside = ZZ.([2, 3, 5]))) ==
          [(1, ZZ(1)), (3, ZZ(3)), (5, ZZ(5)), (15, ZZ(15))]
    @test sort!(Hecke.tame_conductors_degree_2(O, ZZ(200);
                                            unramified_outside = ZZ.([3, 7]))) ==
          [(1, ZZ(1)), (3, ZZ(3)), (7, ZZ(7)), (21, ZZ(21))]
    @test Hecke.tame_conductors_degree_2(O, ZZ(200);
                                       unramified_outside = ZZ.([2])) == [(1, ZZ(1))]

    # Check norms and prime support using ideal arithmetic.
    for K in (quadratic_field(21)[1], cyclotomic_field(15)[1])
      O = maximal_order(K)
      candidates = [(m, norm(radical(m*O))) for m in 1:2:200 if is_squarefree(ZZ(m))]
      for bound in (1, 24, 81, 200)
        for allowed in (ZZ.([2]), ZZ.([3, 5, 7, 11]), ZZ.([7, 11]))
          expected = [(m, n) for (m, n) in candidates if n <= bound &&
                      all(p -> p in allowed, prime_divisors(ZZ(m)))]
          @test sort!(Hecke.tame_conductors_degree_2(O, ZZ(bound);
                                                  unramified_outside = allowed)) == expected
        end
      end
    end
  end

end
