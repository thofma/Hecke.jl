@testset "Integers" begin


    @test is_commutative(ZZ)

    @test modord(3,1) == 1
    @test modord(2,-1) == 1
    @test modord(3,-1) == 1

    @test modord(2,3) == 2

    @test modord(1,0) == 1

    @test modord(-1,0) == 2

    @test_throws ErrorException modord(2, 0)

    @test modord(ZZ(2),ZZ(3)) == ZZ(2)
    @test modord(ZZ(2),ZZ(-1)) == 1

    @test modord(ZZ(1),ZZ(0)) == 1

    @test modord(ZZ(-1),ZZ(0)) == 2

    @test sort(euler_phi_inv(ZZ(4))) == [ZZ(5), ZZ(8), ZZ(10), ZZ(12)]

    @test Hecke.is_prime_power(ZZ(8))

    @test Hecke.is_prime_power(8)

    @test sort(euler_phi_inv(2)) == [3,4,6]

    @test euler_phi(ZZ(5)) == ZZ(4)

    @test carmichael_lambda(ZZ(8)) == ZZ(2)

    @test sort(evaluate.(Hecke.euler_phi_inv_fac_elem(ZZ(4)))) == ZZ.([5, 8 ,10 ,12])

    @test carmichael_lambda(ZZ(1*2^3)) == ZZ(2)

    @test carmichael_lambda(8) == 2

    # `carmichael_lambda` of a factorization
    @test carmichael_lambda(factor(ZZ(2^5 * 3^2 * 7))) == 24
    @test carmichael_lambda(factor(ZZ(45))) == 12

    @test sort(Hecke.squarefree_up_to(2)) == [1,2]

    @testset "Squarefree numbers with prime restrictions" begin
      @test Hecke.squarefree_up_to(30; coprime_to = ZZ.([2]),
                                  prime_base = ZZ.([2, 3, 5])) == [1, 3, 5, 15]
      @test Hecke.squarefree_up_to(30; coprime_to = ZZ.([2, 3, 5]),
                                  prime_base = ZZ.([2, 3, 5])) == [1]

      restrictions = [(ZZ.([2]), ZZ.([2, 3, 5])),
                      (ZZ.([2, 3, 5]), ZZ.([2, 3, 5])),
                      (ZZ.([7]), ZZ.([2, 3, 5])),
                      (ZZ.([6, 35]), ZZ.([2, 3, 5, 7, 11])),
                      (ZZ.([2, 7]), ZZ.([7, 2, 3, 11])),
                      (ZZ.([2, 3]), ZZRingElem[]),
                      (ZZRingElem[], ZZ.([2, 3, 5]))]
      for n in (1, 2, 9, 30, 100), (coprime_to, prime_base) in restrictions
        expected = [m for m in 1:n if is_squarefree(ZZ(m)) &&
                    all(x -> isone(gcd(ZZ(m), x)), coprime_to) &&
                    (isempty(prime_base) || all(p -> p in prime_base, prime_divisors(ZZ(m))))]
        @test Hecke.squarefree_up_to(n; coprime_to, prime_base) == expected
      end
    end

    @testset "Squarefree iterator" begin
      for n in (0, 1, 2, 3, 4, 8, 9, 16, 25, 49, 50, 65, 1000)
        expected = [k for k in 1:n if is_squarefree(ZZ(k))]
        for block_size in (1, 2, 7, 64)
          it = Hecke.squarefree_up_to_iterator(n; block_size = block_size)
          @test eltype(it) == Int
          @test Base.IteratorSize(typeof(it)) == Base.SizeUnknown()
          @test collect(it) == expected
          @test collect(it) == expected
        end
      end

      @test collect(Hecke.squarefree_up_to_iterator(100000)) == Hecke.squarefree_up_to(100000)

      # Taking the first few values must not sieve the whole range or generate
      # all primes up to the square root of the bound.
      it = Hecke.squarefree_up_to_iterator(typemax(Int))
      @test collect(Iterators.take(it, 10)) == [1, 2, 3, 5, 6, 7, 10, 11, 13, 14]

      # Independent iterations over the same iterator keep separate sieve state.
      it = Hecke.squarefree_up_to_iterator(30; block_size = 2)
      a, state_a = iterate(it)
      b, state_b = iterate(it)
      @test a == b == 1
      a, state_a = iterate(it, state_a)
      a, state_a = iterate(it, state_a)
      b, state_b = iterate(it, state_b)
      @test a == 3
      @test b == 2
      @test collect(it) == Hecke.squarefree_up_to(30)

      it = Hecke.squarefree_up_to_iterator(1)
      _, state = iterate(it)
      @test iterate(it, state) === nothing
      @test iterate(it, state) === nothing

      @test_throws ArgumentError Hecke.squarefree_up_to_iterator(-1)
      @test_throws ArgumentError Hecke.squarefree_up_to_iterator(10; block_size = 0)
      @test_throws ArgumentError Hecke.squarefree_up_to_iterator(10; block_size = -1)

      @testset "Coprimality and prime support" begin
        restrictions = [
          (ZZ.([2, 3]), ZZRingElem[]),
          (ZZ.([6, -35]), ZZRingElem[]),
          (ZZ.([1, -1]), ZZRingElem[]),
          (ZZ.([0]), ZZRingElem[]),
          (ZZRingElem[], ZZ.([2, 3, 5])),
          (ZZRingElem[], ZZ.([11, 7, 2])),
          (ZZRingElem[], ZZ.([2, 2, 3, 5])),
          (ZZRingElem[], ZZ.([1009])),
          (ZZ.([2, 7]), ZZ.([2, 3, 5, 7])),
          (ZZ.([2, 3, 5]), ZZ.([2, 3, 5])),
          (ZZ.([0]), ZZ.([2, 3, 5])),
        ]
        for n in (0, 1, 2, 4, 9, 25, 49, 65, 1100)
          squarefree = [k for k in 1:n if is_squarefree(ZZ(k))]
          for (coprime_to, prime_base) in restrictions
            expected = [k for k in squarefree
                        if all(m -> isone(gcd(ZZ(k), m)), coprime_to) &&
                           (isempty(prime_base) || all(p -> p in prime_base, prime_divisors(ZZ(k))))]
            for block_size in (1, 7, 64)
              it = Hecke.squarefree_up_to_iterator(n; coprime_to, prime_base, block_size)
              @test collect(it) == expected
            end
          end
        end

        for n in (1, 2, 65, 1000)
          for coprime_to in (ZZ.([2]), ZZ.([2, 3, 7]))
            @test collect(Hecke.squarefree_up_to_iterator(n; coprime_to)) ==
                  Hecke.squarefree_up_to(n; coprime_to)
          end
          for prime_base in (ZZ.([2, 3, 5]), ZZ.([11, 7, 2]))
            @test collect(Hecke.squarefree_up_to_iterator(n; prime_base)) ==
                  Hecke.squarefree_up_to(n; prime_base)
          end
        end

        @test collect(Hecke.squarefree_up_to_iterator(100; coprime_to = [2], prime_base = [2, 3, 5])) == [1, 3, 5, 15]
        @test collect(Hecke.squarefree_up_to_iterator(100; coprime_to = [6])) ==
              collect(Hecke.squarefree_up_to_iterator(100; coprime_to = ZZ.([2, 3])))
        @test collect(Hecke.squarefree_up_to_iterator(100; coprime_to = [typemin(Int)])) ==
              collect(Hecke.squarefree_up_to_iterator(100; coprime_to = [2]))

        # Preserve the caller's lists and snapshot their contents.
        coprime_to = ZZ.([2])
        prime_base = ZZ.([5, 2, 5, 3])
        it = Hecke.squarefree_up_to_iterator(100; coprime_to, prime_base)
        @test coprime_to == ZZ.([2])
        @test prime_base == ZZ.([5, 2, 5, 3])
        coprime_to[1] = ZZ(3)
        prime_base[4] = ZZ(7)
        @test collect(it) == [1, 3, 5, 15]
        @test collect(it) == [1, 3, 5, 15]

        # A finite prime base bounds the entire enumeration even when n is huge.
        @test collect(Hecke.squarefree_up_to_iterator(typemax(Int); prime_base = [2, 3, 5])) ==
              [1, 2, 3, 5, 6, 10, 15, 30]
        large_prime = next_prime(ZZ(typemax(Int)))
        @test collect(Hecke.squarefree_up_to_iterator(100; prime_base = [large_prime])) == [1]
        @test collect(Hecke.squarefree_up_to_iterator(100; coprime_to = [large_prime])) ==
              Hecke.squarefree_up_to(100)

        # The product of the base primes can exceed the machine integer range.
        prime_base = ZZ.([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
        it = Hecke.squarefree_up_to_iterator(typemax(Int); prime_base)
        @test collect(Iterators.take(it, 10)) == [1, 2, 3, 5, 6, 7, 10, 11, 13, 14]

        for prime_base in ([0], [1], [-2], [4])
          @test_throws ArgumentError Hecke.squarefree_up_to_iterator(100; prime_base)
        end
      end

      @testset "Prime filters" begin
        # Check filtering across blocks and with the existing restrictions.
        for prime_filter in (isodd, p -> p % 3 == 1, Returns(false))
          for n in (0, 1, 2, 49, 1000)
            expected = [m for m in 1:n if is_squarefree(ZZ(m)) &&
                        all(prime_filter, prime_divisors(m))]
            for block_size in (1, 7, 64)
              it = @inferred Hecke.squarefree_up_to_iterator(n;
                                                   prime_filter, block_size)
              @test collect(it) == expected
              @test collect(it) == expected
            end
          end
          for prime_base in (Int[], [2, 3, 5, 7, 11, 13], [3, 5]),
              coprime_to in (Int[], [2, 3])
            expected = [m for m in 1:1000 if is_squarefree(ZZ(m)) &&
                        all(p -> prime_filter(p) &&
                            (isempty(prime_base) || p in prime_base) &&
                            !(p in coprime_to), prime_divisors(m))]
            it = Hecke.squarefree_up_to_iterator(1000;
              prime_filter, prime_base, coprime_to, block_size = 7)
            @test collect(it) == expected
          end
        end

        seen = Int[]
        prime_filter = p -> begin
          push!(seen, p)
          return true
        end
        it = Hecke.squarefree_up_to_iterator(1000;
                                             prime_filter, block_size = 7)
        @test collect(it) == Hecke.squarefree_up_to(1000)
        @test all(is_prime, seen)
        @test collect(Hecke.squarefree_up_to_iterator(typemax(Int);
                       prime_base = [2, 3, 5],
                       prime_filter = p -> p % 3 == 1)) == [1]

        it = Hecke.squarefree_up_to_iterator(typemax(Int);
                                              prime_filter = p -> p % 3 == 1)
        @test collect(Iterators.take(it, 10)) ==
              [1, 7, 13, 19, 31, 37, 43, 61, 67, 73]
      end
    end

    @test support(QQ(2)) == [2]

    @test issetequal(euler_phi_inv(1), [1, 2])

    let
      n = 100
      for n in [n, - n], T in [Int8, Int32, Int, BigInt, ZZRingElem]
        v = @inferred coprime_residues(T(n))
        @test length(v) == 40
        @test all(x -> gcd(x, n) == 1, v)
        @test coprime_residues(T(0)) == T[]
        @test coprime_residues(T(1)) == T[0]
        @test coprime_residues(T(-1)) == T[0]
      end
    end

    # rational reconstruction of machine integers, with keywords
    let
      @test rational_reconstruction(34, 101) == (true, 1, 3)
      for et in [false, true]
        @test rational_reconstruction(34, 101; error_tolerant = et) ==
              rational_reconstruction(ZZ(34), ZZ(101); error_tolerant = et)
      end
    end

    # divisors including units, from a factorization
    let
      D = collect(Divisors(factor(ZZ(12)); units = true))
      @test length(D) == 12
      @test issetequal(D, [u * d for d in divisors(ZZ(12)) for u in [1, -1]])
    end
end

@testset "Factored integers and rationals" begin
  # Recombine units and nonunits, including repeated bases and aliased output.
  for exponent in (1, 2), bases in ([-6], [-6, 10, 10])
    z = FacElem(ZZ.(bases), fill(ZZ(exponent), length(bases)))
    expected = prod(bases)^exponent
    @test evaluate(z) == expected
    @test evaluate(factor_coprime(z)) == expected
    @test evaluate(factor(z)) == expected
  end
  for n in (-1, 1)
    @test evaluate(FacElem(factor(ZZ(n)))) == n
  end
  for R in (ZZ, QQ)
    @test evaluate(FacElem(R, Dict(R(0) => 0, R(3) => 1))) == 3
    @test isone(evaluate(FacElem(R, Dict(R(2) => 0, R(3) => 0))))
    @test isone(FacElem(R))
    @test isone(FacElem(R, Dict(R(-1) => 2)))
    @test !isone(FacElem(R, Dict(R(-1) => 1)))
    @test isone(evaluate(FacElem(R, Dict(R(1) => 5))))
    @test isone(evaluate(FacElem(R, Dict(R(1) => 1, R(2) => 0))))
    @test evaluate(FacElem(R, Dict(R(1) => 1, R(-1) => 1))) == -1
  end
  @test isone(evaluate(FacElem(ZZ, Dict(ZZ(2) => 2, ZZ(4) => -1))))
  @test_throws DomainError evaluate(FacElem(ZZ, Dict(ZZ(2) => -1, ZZ(3) => 1)))
  a, b = FacElem(QQ.([2, 3]), ZZRingElem[1, 1]),
         FacElem(QQ.([3, 5]), ZZRingElem[-1, 1])
  @test evaluate(mul!(b, a, b)) == 10
  @test evaluate(a) == 6
end

@testset "Integer CRT and bounded reconstruction" begin
  # Check every residue across the iterative and tree thresholds.
  primes = ZZ.(Hecke.primes_up_to(251))
  for n in (1, 14, 15, 49, 50, 51)
    moduli = primes[1:n]
    modulus = prod(moduli)
    env = crt_env(moduli)
    for value in (modulus^2 + 1, -modulus^2 - 1)
      residues = mod.(value, moduli)
      @test crt_inv(value, env) == residues
      @test Hecke.crt_inv!(deepcopy(moduli), value, env) == residues
      @test Hecke.crt_inv_tree!(similar(moduli), value, env) == residues
      x = crt_signed(residues .+ sign(value) .* 2 .* moduli, env)
      @test 1 - modulus <= 2 * x <= modulus
      @test all(iszero(mod(x - r, m)) for (r, m) in zip(residues, moduli))
    end
  end
  for a in 0:28
    candidates = [(n, d) for n in -2:2 for d in 1:3
                  if gcd(n, d) == 1 && mod(a*d - n, 29) == 0]
    ok, n, d = rational_reconstruction(ZZ(a), ZZ(29), ZZ(2), ZZ(3))
    @test ok == !isempty(candidates)
    if ok
      @test (n, d) == only(candidates)
    end
  end
end

@testset "Balanced product and evaluation" begin
  # Direct products and sums check unbalanced levels and an empty polynomial.
  for n in (1, 2, 3, 7, 8, 9)
    terms = [ZZ((-1)^i * i) for i in 1:n]
    @test Hecke.my_prod(terms) == prod(BigInt.(terms))
    @test Hecke.my_eval(terms, ZZ(-2)) == sum(terms[i]*(-2)^(i - 1) for i in 1:n)
  end
  R, _ = ZZ[:x]
  @test Hecke.my_eval(zero(R), ZZ(2)) == 0
end

@testset "Coprime bases" begin
  # Include overlapping prime powers and units that should disappear.
  for algorithm in (Hecke.coprime_base_bach, Hecke.coprime_base_bernstein)
    for (input, expected) in (([11], [11]), ([1, 1], Int[]), ([1, 6], [6]),
                              ([6, 1], [6]), ([6, 10, 1], [2, 3, 5]),
                              ([6, 10, 9, 25], [2, 3, 5]),
                              ([18, 12, 25], [2, 3, 25]))
      @test sort(algorithm(ZZ.(input))) == expected
    end
  end
  for (a, b, expected) in ((1, 1, Int[]), (1, 5, [5]), (5, 1, [5]),
                           (6, 35, [6, 35]), (6, 10, [2, 3, 5]),
                           (4, 16, [4]), (12, 18, [2, 3]))
    @test sort(Hecke.pair_bernstein(ZZ(a), ZZ(b))) == expected
  end
  for (input, expected) in ((Int[], Tuple{Int, Int}[]), ([2], [(2, 2)]),
                            ([2, 3, 5, 7], [(2, 2), (3, 9), (5, 5), (7, 1)]))
    @test sort(Hecke.split_bernstein(ZZ(90), ZZ.(input))) == expected
  end
end

@testset "Coefficientwise integer CRT" begin
  # Recombine known coefficients with unequal residue degrees and both signs.
  p, q = ZZRingElem[5, 7]
  env = crt_env([p, q])
  @test startswith(sprint(show, env), "CRT data for moduli")
  R, x = ZZ[:x]
  f = 7*x^3 + 5*x - 17
  a, b = [map_coefficients(c -> mod(c, m), f) for m in (p, q)]
  @test Hecke.induce_crt(a, p, b, q, true) == (f, 35)
  @test Hecke.induce_crt(a, p, b, q) == (f + 35, 35)

  rings = [residue_ring(ZZ, m)[1] for m in (5, 7)]
  @test Hecke.induce_crt([change_base_ring(S, f) for S in rings], env) == f + 35

  entries = ZZRingElem[-17, 0, 9, 16]
  residues = [matrix(S, 2, 2, S.(entries)) for S in rings]
  @test Hecke.induce_crt(residues, env, true) == matrix(ZZ, 2, 2, entries)
  @test Hecke.induce_crt(residues, env) == matrix(ZZ, 2, 2, mod.(entries, p*q))
end

@testset "Factored element transformations" begin
  # Each output is the power product determined by one matrix column.
  values = QQFieldElem[2//3, -5//2, 7]
  factors = [FacElem(Dict(value => 1)) for value in values]
  exponents = matrix(ZZ, 3, 4, [1, 0, 2, -1, -1, 1, 0, 2, 0, 2, 1, -2])
  expected = [prod(values[i]^Int(exponents[i, j]) for i in 1:3) for j in 1:4]
  @test evaluate.(Hecke.transform(factors, exponents)) == expected
  @test evaluate.(factors) == values
  a, b, c = values
  transformations = (
    (Hecke.TrafoSwap{ZZRingElem}(1, 3), [c, b, a]),
    (Hecke.TrafoAddScaled(1, 2, ZZ(-2)), [a, b*a^-2, c]),
    (Hecke.TrafoPartialDense(2, 2:3, 2:3, matrix(ZZ, 2, 2, [1, 2, 0, 1])),
     [a, b*c^2, c]),
    (Hecke.TrafoParaAddScaled(1, 3, ZZ.([2, 1, 1, 1])...), [a^2*c, b, a*c]),
    (Hecke.TrafoDeleteZero{ZZRingElem}(1), [b, c, a]),
  )
  for (transformation, output) in transformations
    transformed = copy(factors)
    Hecke.transform_left!(transformed, transformation)
    @test evaluate.(transformed) == output
  end
end

@testset "Factored element arithmetic" begin
  # Compare operations on power products with operations on the expanded rationals.
  @test_throws ArgumentError FacElem(QQ, [ZZ(2)], [ZZ(1)])
  @test_throws ArgumentError FacElem(QQ, Dict(ZZ(2) => ZZ(1)))
  @test_throws ErrorException FacElem(QQ, [QQ(2)], [ZZ(1), ZZ(2)])
  @test_throws ErrorException FacElem(QQFieldElem[], ZZRingElem[])
  @test_throws ErrorException FacElem(Dict{QQFieldElem, ZZRingElem}())

  x = FacElem(QQ, Dict(QQ(2) => 3, QQ(3) => -2))
  y = FacElem(QQ(5))
  M = parent(x)
  @test base_ring(M) === QQ
  @test Hecke.base_ring_type(typeof(M)) === QQField
  @test length(collect(x)) == length(x) == 2
  @test eltype(x) == Pair{QQFieldElem, ZZRingElem}
  @test FacElem(x) === FacElem{QQFieldElem}(x) === x
  @test evaluate(M(QQ(5))) == 5
  @test evaluate(x*M()) == evaluate(M()*x) == 8//9
  @test evaluate(x*QQ(5)) == evaluate(QQ(5)*x) == 40//9
  @test evaluate(div(x, y)) == 8//45
  @test Hecke.max_exp(x) == Hecke.maxabs_exp(x) == 3
  @test Hecke.min_exp(x) == -2
  @test sprint(show, M) == "Factored elements over $(QQ)"
  @test Hecke.AbstractAlgebra.expressify(M()) == 1
  @test occursin("5", sprint(show, y))
  @test hash(x, UInt(1)) == hash(copy(x), UInt(1))

  powered = copy(x)
  Hecke.pow!(powered, -2)
  @test evaluate(powered) == (9//8)^2
  @test evaluate(x) == 8//9
end

@testset "Arithmetic of integers and rationals" begin
  # Use small inputs whose divisors, unit groups and prime support are explicit.
  @test_throws ErrorException modord(ZZ(2), ZZ(0))
  @test_throws ErrorException modord(ZZ(2), ZZ(4))
  @test_throws ErrorException modord(2, 4)
  @test sort(euler_phi_inv(big(4))) == [5, 8, 10, 12]
  if Sys.WORD_SIZE == 64
    @test isempty(euler_phi_inv((1 << 56) + 1))
  end
  @test euler_phi(FacElem(Dict(ZZ(36) => 1))) == 12
  @test carmichael_lambda(FacElem(Dict(ZZ(4) => 1))) == 2
  @test carmichael_lambda(FacElem(Dict(ZZ(2) => 1))) == 1
  @test carmichael_lambda(ZZ(12)) == 2
  @test radical(72) == radical(ZZ(72)) == 6
  @test Hecke.squarefree_part(ZZ(-72)) == -2
  factors = factor(ZZ, QQ(-12, 35))
  @test unit(factors) == -1
  @test Dict(factors) == Dict(ZZ(2) => 2, ZZ(3) => 1, ZZ(5) => -1, ZZ(7) => -1)
  @test sort(support(QQ(-12, 35))) == [2, 3, 5, 7]
  @test sort(support(ZZ(-12))) == [2, 3]

  for a in (ZZ(72), FacElem(Dict(ZZ(72) => 1)))
    d = Divisors(a; units = true, power = 2)
    @test sort(vec(collect(d))) == [-6, -3, -2, -1, 1, 2, 3, 6]
    @test startswith(sprint(show, d), "Divisors of 72")
  end
  for R in (ZZ, parent(1))
    G, m = unit_group(R)
    @test m(G[1]) == -1
    @test preimage(m, R(-1)) == G[1]
    @test m(zero(G)) == 1
    @test preimage(m, R(1)) == zero(G)
  end

  G, m = sunit_group_fac_elem([2, 3])
  @test startswith(sprint(show, m), "SUnits (in factored form)")
  for a in (-12, ZZ(-12), -4//3, QQ(-4, 3), FacElem(QQ(-4, 3)))
    u = preimage(m, a)
    @test parent(u) === G
    @test evaluate(m(u)) == (a isa FacElem ? evaluate(a) : a)
  end
  _, m = sunit_group([2, 3])
  @test startswith(sprint(show, m), "SUnits map")
  @test m(preimage(m, QQ(-4, 3))) == -4//3
  G, m = sunit_group(Int[])
  @test Set(m(g) for g in G) == Set(QQ.([-1, 1]))
end
