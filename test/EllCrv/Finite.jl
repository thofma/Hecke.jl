#using Hecke.Random
#using Hecke.RandomExtensions

@testset "Elliptic curves over finite fields" begin

  R1 = GF(23)
  R2, a2 = Native.finite_field(23, 1, "a")
  R3, a3 = Native.finite_field(ZZRingElem(23), 1, "a")
  R4, a4 = Native.finite_field(23, 2, "a")
  R4_, a4_ = finite_field(23, 2, "a")

  E1 = elliptic_curve(R1, [2, 3])
  E2 = elliptic_curve(R2, [2, 3])
  E3 = elliptic_curve(R3, [2, 3])
  E4 = elliptic_curve(R4, [2, 3])
  E4_ = elliptic_curve(R4_, [2, 3])
  E5 = elliptic_curve(R4, [1, 2, 3, 0, 6])

  @testset "Random point construction" begin
    @inferred rand(E1)
    @inferred rand(E2)
    @inferred rand(E3)
    @inferred rand(E4)
    @inferred rand(E4_)
    @inferred rand(E5)

    T = EllipticCurvePoint{elem_type(R1)}
    @test rand(rng, E1) isa T
    @test rand(rng, E1, 3) isa Vector{T}

    @test reproducible(E1)
  end

  @testset "Points with given x-coordinate" begin
    # Against a search over all y: each finite field type, each
    # characteristic, short and long forms, 0, 1 and 2 points above x.
    coefficients = [[0, 0, 0, 1, 1], [0, 0, 0, -1, 0], [1, 2, 3, 4, 5],
                    [1, 0, 1, 1, 0], [0, 1, 0, 0, 1], [1, 0, 0, 0, 1],
                    [0, 0, 1, 0, 0], [0, 0, 1, 1, 1]]
    K, = finite_field(7, 2, "a")
    Kt, t = K[:t]
    L, = finite_field(t^2 - gen(K), "b") # an extension of an extension
    fields = [GF(2), Native.GF(2), Native.GF(ZZ(2)), GF(2, 3),
              Native.GF(2, 3), Native.GF(ZZ(2), 3), GF(3), GF(3, 2),
              Native.GF(3, 2), Native.GF(7), Native.GF(ZZ(7)), GF(7),
              Native.GF(ZZ(7), 2), K, GF(13)]
    numbers_of_points = Set{Int}()
    for F in fields
      T = EllipticCurvePoint{elem_type(F)}
      for c in coefficients
        E = elliptic_curve(F, map(F, c); check = false)
        is_zero(discriminant(E)) && continue
        for x in F
          Ps = @inferred points_with_x_coordinate(E, x)
          @test Ps isa Vector{T}
          @test allunique(Ps)
          @test Set(P[2] for P in Ps) ==
                Set(y for y in F if is_on_curve(E, [x, y]))
          @test all(P -> parent(P) === E && P[1] == x, Ps)
          @test all(P -> parent(P[1]) === parent(P[2]) === F, Ps)
          push!(numbers_of_points, length(Ps))
        end
        @test Set(points_with_x_coordinate(E, 1)) ==
              Set(points_with_x_coordinate(E, F(1)))
      end
    end
    @test numbers_of_points == Set([0, 1, 2])

    # Larger fields: y^2 + (x + 3)y = g is (2y + x + 3)^2 = d, and Euler's
    # criterion for d gives the number of points.
    p = next_prime(ZZ(2)^64)
    for F in (GF(p), Native.GF(p), GF(p, 2), GF(next_prime(2^30), 3), L)
      E = elliptic_curve(F, map(F, [1, 2, 3, 4, 5]))
      for _ in 1:20
        x = rand(rng, F)
        Ps = points_with_x_coordinate(E, x)
        d = (x + 3)^2 + 4*(x^3 + 2*x^2 + 4*x + 5)
        n = is_zero(d) ? 1 : is_one(d^div(order(F) - 1, 2)) ? 2 : 0
        @test length(Ps) == n && allunique(Ps)
        @test all(P -> is_on_curve(E, [x, P[2]]) && P[1] == x, Ps)
      end
    end
  end

  @testset "Distribution of random points" begin
    # Each point has probability 1/n, n the number of points. Its number of
    # occurrences in N draws is within 9 standard deviations of N/n, except
    # with probability below 10^-15. If the point at infinity and the points
    # of order 2 came twice as often as the others, they would be at least 15
    # standard deviations off.
    N = 20000
    function is_uniform(E)
      n = Int(order(E))
      count = Dict{elem_type(E), Int}()
      for _ in 1:N
        P = rand(rng, E)
        count[P] = get(count, P, 0) + 1
      end
      return length(count) == n &&
             all(c -> (c - N/n)^2 <= 81 * N/n * (1 - 1/n), values(count))
    end
    for (F, a, n) in ((GF(7), [6, 0], 8),                 # E[2] rational
                      (Native.GF(7), [6, 0], 8),
                      (GF(7), [1, 2, 3, 4, 5], 9),        # no point of order 2
                      (GF(3, 2), [0, 1, 0, 0, 1], 12),
                      (GF(2, 3), [1, 0, 0, 0, 1], 4),     # ordinary
                      (GF(2, 2), [0, 0, 1, 0, 0], 9),     # supersingular
                      (GF(2), [0, 0, 1, 1, 1], 1),        # infinity only
                      (GF(3), [2, 2], 1))
      E = elliptic_curve(F, map(F, a))
      @test order(E) == n
      @test is_uniform(E)
      @test parent(rand(rng, E)) === E
    end
  end

  @testset "Smallest signed scalars" begin
    # The curve has 24 points, so scalars can be reduced modulo 24.
    P = E1([R1(3), R1(6)])
    for T in (Int8, Int, Int128)
      n = typemin(T)
      @test n*P == mod(n, 24)*P
    end
  end

  @testset "Scalar multiplication" begin
    # n * P against repeated addition: every point and more multiples than the
    # group has elements, over every kind of field, then large fields and
    # scalars against the scalar modulo the order of the group.
    function multiples_agree(E, points)
      K = base_field(E)
      N = length(points)
      @test all(points) do P
        x, y, z = deepcopy(P[1]), deepcopy(P[2]), P[3]
        S = infinity(E)
        for n in 0:(2 * N + 2)
          for (Q, T) in ((n * P, S), (-n * P, -S))
            Q == T && parent(Q) === E && parent(Q[1]) === K || return false
          end
          S = S + P
        end
        return P[1] == x && P[2] == y && P[3] == z
      end
    end

    function all_points(E)
      K = base_field(E)
      a1, a2, a3, a4, a6 = a_invariants(E)
      points = [E([x, y]) for x in K for y in K
                if y^2 + a1*x*y + a3*y == x^3 + a2*x^2 + a4*x + a6]
      return push!(points, infinity(E))
    end

    F7 = GF(7)
    F7x, x = F7[:x]
    F49 = GF(7, 2)
    F49y, y = F49[:y]
    fields = [Native.GF(5), GF(5), Native.GF(7), GF(7), Native.GF(23), GF(23),
              finite_field(x - 3)[1], finite_field(y - gen(F49))[1],
              Native.finite_field(7, 1, "a")[1], Native.GF(ZZ(7)),
              Native.finite_field(ZZ(7), 1, "a")[1],
              Hecke.AbstractAlgebra.GF(7),
              GF(5, 2), Native.GF(5, 2), Native.GF(ZZ(5), 2), GF(7, 2),
              # characteristic 2 and 3, in affine coordinates
              GF(2), GF(2, 3), Native.GF(3), GF(3), GF(3, 2)]
    for K in fields
      p = characteristic(K)
      curves = [[1, 1, 1, 1, 1], [1, 2, 3, 4, 5], [1, 0, 0, 2, 3],
                [0, 1, 0, 1, 0], [0, 0, 1, 0, 0]]
      # j = 0, points of order 3; j = 1728, points of order 2; and another
      p > 2 && append!(curves, [[0, 0, 0, 0, 1], [0, 0, 0, -1, 0],
                                [0, 0, 0, 1, 1]])
      for a in curves
        E = elliptic_curve(K, a; check = false)
        iszero(discriminant(E)) && continue
        points = all_points(E)
        multiples_agree(E, points)
        @inferred 5 * points[1]
      end
    end

    # the word size and its neighbours, where sums and products may overflow
    for q in (ZZ(typemax(UInt32)), ZZ(typemax(Int)), ZZ(typemax(UInt))),
        p in (first(n for n in q:-1:1 if is_prime(n)), next_prime(q))
      for K in (fits(UInt, p) ? Native.GF(UInt(p)) : Native.GF(p), GF(p)),
          a in ([0, 0, 0, -1, 2], [-1, -2, -3, -4, 5])
        E = elliptic_curve(K, a)
        for _ in 1:5
          P = rand(rng, E)
          Q = infinity(E)
          @test all(0:40) do n
            fl = n * P == Q
            Q = Q + P
            return fl
          end
          # [m]([n]P) = [mn]P with mn beyond a word
          m, n = rand(rng, ZZ(1):p), rand(rng, ZZ(1):p)
          @test m * (n * P) == (m * n) * P
          @test m * P + n * P == (m + n) * P
        end
      end
    end

    # scalars of every type, on a curve with 24 points
    for E in (E1, elliptic_curve(Native.GF(23), [2, 3]))
      P = E([3, 6])
      multiple(n) = sum(P for _ in 1:Int(mod(ZZ(n), 24)); init = infinity(E))
      for T in (Int8, UInt8, Int, UInt, Int128, UInt128),
          n in (typemin(T), typemax(T))
        @test n * P == multiple(n)
      end
      for n in (ZZ(2)^64, ZZ(2)^64 + 5, -ZZ(3)^50, ZZ(typemin(Int)) - 1)
        @test n * P == multiple(n)
        @test BigInt(n) * P == multiple(n)
      end
    end

    # in place, with the result in P, with a buffer, and between finite points
    # and the point at infinity
    for E in (elliptic_curve(Native.GF(23), [2, 3]), E1, E4)
      P = E([3, 6])
      P5 = P + P + P + P + P
      R = infinity(E)
      @test mul!(R, 5, P) === R == P5
      @test mul!(R, 24, P) === R == infinity(E)
      @test mul!(R, 5, P, infinity(E)) === R == P5
      @test mul!(R, 0, P) === R == infinity(E)
      Q = E([3, 6])
      @test mul!(Q, -5, Q) === Q == -P5
      @test_throws ArgumentError mul!(R, 5, P, R)
      @test_throws ArgumentError mul!(infinity(E5), 5, E4([3, 6]))
    end
    # a buffer on another curve, in affine and in Jacobian coordinates
    for n in (1, 5)
      @test_throws ArgumentError mul!(infinity(E4), n, E4([3, 6]), infinity(E5))
    end
  end

  @testset "Order computation (Exhaustive_search)" begin
    @test 24 == @inferred Hecke.order_via_exhaustive_search(E1)
  end


  @testset "Order computation (Legendre)" begin
    @test 24 == @inferred Hecke.order_via_legendre(E1)
  end

  @testset "Hasse interval" begin
    l = @inferred hasse_interval(E1)
    @test l[1] <= 24 && 24 <= l[2]
    l = @inferred hasse_interval(E2)
    @test l[1] <= 24 && 24 <= l[2]
    l = @inferred hasse_interval(E3)
    @test l[1] <= 24 && 24 <= l[2]
    l = @inferred hasse_interval(E4)
    @test l[1] <= 576 && 576 <= l[2]
    l = @inferred hasse_interval(E4_)
    @test l[1] <= 576 && 576 <= l[2]

  end

  @testset "Trace of Frobenius" begin
   E = elliptic_curve(GF(7,2), [1, 2, 3, 4, 5])
   @test -13 == @inferred trace_of_frobenius(E)
   @test 71 == @inferred trace_of_frobenius(E,2)
   @test -286 == @inferred trace_of_frobenius(E,3)
   E = elliptic_curve_from_j_invariant(GF(2, 4)(0))
   @test trace_of_frobenius(E, 2) == 32
   @test trace_of_frobenius(E, 3) == 128

   R,x = polynomial_ring(GF(59))
   E = elliptic_curve(x^3+54*x+31,x)
   @test trace_of_frobenius(E) == 15
  end

  @testset "Schoofs algorithm" begin
    @test 24 == @inferred Hecke.order_via_schoof(E1)
    @test 24 == @inferred Hecke.order_via_schoof(E2)
    @test 24 == @inferred Hecke.order_via_schoof(E3)
    @test 576 == @inferred Hecke.order_via_schoof(E4)
    @test 576 == @inferred Hecke.order_via_schoof(E4_)
  end

  @testset "Point counting" begin
    RR = GF(2)
    E = elliptic_curve(RR,[1, 1, 0, 0, 1])
    @test 2 == @inferred order(E)
    RR = GF(3)
    E = elliptic_curve(RR, [1, 1])
    @test 4 == @inferred order(E)

    RR = GF(3,6)
    E = elliptic_curve(RR, [1,2,0,1,1])
    @test 784 == @inferred order(E)

    @test 24 == @inferred order(E1)
    @test 24 == @inferred order(E2)
    @test 24 == @inferred order(E3)
    @test 576 == @inferred order(E4)
    @test 576 == @inferred order(E4_)
  end

  @testset "Supersingular" begin
    g = @inferred supersingular_polynomial(2)
    R = parent(g)
    J = gen(R)
    g == J

    g = @inferred supersingular_polynomial(193)
    R = parent(g)
    J = gen(R)
    f = J^16 + 60*J^15 + 22*J^14 + 101*J^13 + 126*J^12 + 173*J^11 + 72*J^10 + 49*J^9 + 132*J^8 + 44*J^7 + 124*J^6 + 141*J^5 + 108*J^4 + 15*J^3 + 26*J^2 + 48*J + 23
    @test g == f

    for K in [GF(193), GF(ZZ(193)), GF(193, 1),
              GF(193, 1), GF(ZZ(193), 1), GF(193, 4), GF(ZZ(193), 3),
              GF(193, 3), GF(ZZ(193), 3)]

      E = elliptic_curve_from_j_invariant(K(169))
      @test @inferred is_supersingular(E)
      @inferred is_probable_supersingular(E)

      E = elliptic_curve_from_j_invariant(K(170))
      @test @inferred is_ordinary(E)
    end

    # brute-force check for small primes:
    # it is trivial to factor supersingular_polynomial, and check all the candidates for j-invariant
    p = 2
    for _ in 1:10
      K = GF(p,2)
      jss = roots(change_base_ring(K, supersingular_polynomial(p)))
      for jc in K
        E = elliptic_curve_from_j_invariant(jc)
        expected_supersingular = jc in jss
        @test @inferred is_supersingular(E) == expected_supersingular
      end
      p = next_prime(p)
    end

    K = GF(103)
    E = elliptic_curve_from_j_invariant(K(24))
    @test @inferred is_supersingular(E) == true

    K = GF(15485863)
    @test @inferred !is_supersingular(elliptic_curve_from_j_invariant(K(0)))
    @test @inferred is_supersingular(elliptic_curve_from_j_invariant(K(1728)))

    K = GF(15485917)
    @test @inferred !is_supersingular(elliptic_curve_from_j_invariant(K(0)))
    @test @inferred !is_supersingular(elliptic_curve_from_j_invariant(K(1728)))

    K = GF(15485927)
    @test @inferred is_supersingular(elliptic_curve_from_j_invariant(K(0)))
    @test @inferred is_supersingular(elliptic_curve_from_j_invariant(K(1728)))

    K = GF(15485933)
    @test @inferred is_supersingular(elliptic_curve_from_j_invariant(K(0)))
    @test @inferred !is_supersingular(elliptic_curve_from_j_invariant(K(1728)))

    K = GF(193, 3)
    a = gen(K)
    E = elliptic_curve_from_j_invariant(a)
    @test !(@inferred is_supersingular(E))
    @inferred is_probable_supersingular(E)

    # A j-invariant with complex multiplication by an order of discriminant d
    # and class number 1 is supersingular exactly when p does not split in
    # Q(sqrt(d)) (Deuring). Phi_2(-3375, X) has the double root -3375.
    cm = [(-7, -3375), (-8, 8000), (-11, -32768), (-12, 54000),
          (-16, 287496), (-19, -884736), (-27, -12288000), (-28, 16581375),
          (-43, -884736000), (-67, -147197952000),
          (-163, -262537412640768000)]
    for p in [ZZ(1013), next_prime(ZZ(2)^61), next_prime(ZZ(2)^127 + 50)]
      for K in [GF(p), GF(p, 2)], (d, j) in cm
        E = elliptic_curve_from_j_invariant(K(j))
        @test is_supersingular(E) == (kronecker_symbol(ZZ(d), p) != 1)
      end
    end

    # the table of class number 1 j-invariants against the Hilbert class
    # polynomials, and the walk (without the table) against Deuring's criterion
    Zx, x = ZZ[:x]
    @test length(Set(first.(Hecke._CLASS_NUMBER_ONE_J_INVARIANTS))) == 13
    for (d, j) in Hecke._CLASS_NUMBER_ONE_J_INVARIANTS
      @test hilbert_class_polynomial(d, Zx) == x - j
    end
    for p in [ZZ(1013), next_prime(ZZ(2)^61), next_prime(ZZ(2)^127 + 50)]
      F = GF(p)
      for (d, j) in Hecke._CLASS_NUMBER_ONE_J_INVARIANTS
        @test Hecke._is_supersingular_prime_field(F(j)) ==
          (kronecker_symbol(ZZ(d), p) != 1)
      end
    end

    # every j in F_p; at (191, 150), (239, 68) and (359, 91) all three paths
    # stay in F_p
    for p in filter(is_prime, 5:400)
      F = GF(p)
      ss = roots(map_coefficients(F, supersingular_polynomial(p)))
      @test all(F) do j
        is_supersingular(elliptic_curve_from_j_invariant(j)) == (j in ss)
      end
    end

    # large p: roots of Hilbert class polynomials H_{-q} for p inert in
    # Q(sqrt(-q)) are supersingular (h(-q) odd, so one is in F_p); a point P
    # with (p + 1)*P != 0 shows that a curve is ordinary
    for p in [next_prime(ZZ(2)^61), next_prime(ZZ(2)^127 + 50)]
      F = GF(p)
      for q in [23, 31, 47, 59, 71, 79, 83, 103, 107, 127]
        kronecker_symbol(ZZ(-q), p) == -1 || continue
        r = roots(map_coefficients(F, hilbert_class_polynomial(-q, Zx)))
        @test all(j -> is_supersingular(elliptic_curve_from_j_invariant(j)), r)
      end
      for j in F.(1:20)
        E = elliptic_curve_from_j_invariant(j)
        @test !is_zero((p + 1) * rand(rng, E))
        @test !is_supersingular(E)
      end
    end

    # the specialised modular polynomial and one step of a path
    F = GF(1013, 2)
    Fx, X = polynomial_ring(F, :X)
    S, (x, y) = polynomial_ring(ZZ, [:x, :y])
    Phi2 = map_coefficients(F, classical_modular_polynomial(S, 2))
    for j in [F(-3375), F(8000), gen(F), gen(F) + 5]
      a, b, c = Hecke._modular_polynomial_2(j)
      f = X^3 + a*X^2 + b*X + c
      @test f == evaluate(Phi2, [Fx(j), X])
      for back in roots(f)
        step = Hecke._next_2_isogeny_step(j, back)
        if step === nothing
          @test length(roots(divexact(f, X - back))) == 0
        else
          @test (X - back) * (X - step[1]) * (X - step[2]) == f
        end
      end
    end
  end

  @testset "is_supersingular: different base field types" begin
    for K in [finite_field(37, 2, :a; cached = false)[1],
              finite_field(ZZ(37), 2, :a; cached = false)[1],
              Native.finite_field(37, 2, :a; cached = false)[1],
              Native.finite_field(ZZ(37), 2, :a; cached = false)[1],
              GF(37, 2; cached = false),
              GF(ZZ(37), 2; cached = false),
              Native.GF(37, 2; cached = false),
              Native.GF(ZZ(37), 2; cached = false)]
      # F_{37^2} = F_{37}(sqrt(15))
      # 3 +- sqrt(15): supersingular, roots of x^2 + 31*x + 31
      # 13 +- 5*sqrt(15): ordinary, roots of x^2 + 11*x + 16
      #   Phi_2(j, Y) splits over F_{37^2}
      Kx, x = polynomial_ring(K, :x; cached = false)
      j1 = first(roots(x^2 + 31*x + 31))
      @test is_supersingular(elliptic_curve_from_j_invariant(j1))
      j2 = first(roots(x^2 + 11*x + 16))
      @test !is_supersingular(elliptic_curve_from_j_invariant(j2))
    end
  end

  @testset "Order of points" begin
    function test_bsgs_with_curve(E, count)
      fN = factor(order(E))
      for i in 1:count
        P = rand(E)
        n = Hecke._point_order_bsgs(P, ZZ(1))

        @test n*P == infinity(E)

        # check minimality: the numbers involved are very small, it is ok to factorize them
        for (p, _) in factor(n)
          @test !is_infinite(divexact(n, p) * P)
        end

        # check variant with factorized multiple of order
        @test n == order(P, factor(30*n))

        # check _order_elem_via_fac
        @test n == Hecke._order_elem_via_fac(P)

        # check variant with group order divisor
        for (p, _) in fN
          @test n == Hecke._point_order_bsgs(P, p)
        end
      end
    end

    K = finite_field(103; cached = false)[1]
    E = elliptic_curve(K, [1, 18])
    test_bsgs_with_curve(E, 10)

    P = E([33, 91])
    @test order(P) == 19
    @test Hecke._order_elem_via_fac(P) == 19

    P = E([38, 82])
    @test order(P) == 114
    @test Hecke._order_elem_via_fac(P) == 114

    K, a = finite_field(103, 2; cached = false)
    E = elliptic_curve(K, [a, one(K)])
    test_bsgs_with_curve(E, 10)

    K = finite_field(2, 9; cached = false)[1]
    E = elliptic_curve(K, [0,0, 1,1,1])
    test_bsgs_with_curve(E, 10)

    K = finite_field(2, 9; cached = false)[1]
    E = elliptic_curve(K, [1,0, 0,0,1])
    test_bsgs_with_curve(E, 10)

    # y^2 = (x-1)*(x-2)*(x-3) = x^3 - 6 * x^2 + 11*x - 6 (mod 10007)
    K = finite_field(10007; cached = false)[1]
    E = elliptic_curve(K, [0, -6, 0, 11, -6])
    test_bsgs_with_curve(E, 10)

    @test order(E([1, 0])) == 2
    @test order(E([2, 0])) == 2
    @test order(E([3, 0])) == 2
    @test order(E([3, 0]), factor(ZZ(6))) == 2
    @test order(E([3, 0]), factor(ZZ(36))) == 2

    # y^2 = x^3 + x over F_p with p = 10^9+7
    # (1, 940286407) is 4-torsion
    F = finite_field(10^9+7; cached=false)[1]
    E = elliptic_curve(F, [1,0])
    @test order(E([1,940286407])) == 4
    @test order(E([1,940286407]), factor(ZZ(16))) == 4
    @test order(E([1,940286407]), factor(ZZ(60))) == 4
  end

  @testset "Abelian group structure and disc log" begin
    E = elliptic_curve(GF(11), [2, 5])
    A, = abelian_group(E)
    @test elementary_divisors(A) == [10]
    P = rand(E)
    Q = rand(1:10) * P
    m = disc_log(P, Q)
    @test m * P == Q

    E = elliptic_curve(GF(41), [2, 5])
    A, = abelian_group(E)
    @test elementary_divisors(A) == [2, 22]
    P = rand(E)
    Q = rand(1:22) * P
    m = disc_log(P, Q)
    @test m * P == Q

    # trivial group
    E = elliptic_curve(GF(2), [0, 0, 1, 1, 1])
    A, = abelian_group(E)
    @test elementary_divisors(A) == []
    P = rand(E)
    Q = rand(E)
    m = disc_log(P, Q)
    @test m * P == Q

    F = GF(3)
    Fx, x = F["x"]
    f = x^6 + 2*x^4 + x^2 + 2*x + 2
    F, a = finite_field(f)
    E = elliptic_curve([a^4 + a^3 + 2*a^2 + 2*a, 2*a^5 + 2*a^3 + 2*a^2 + 1])
    A, = abelian_group(E)
    @test elementary_divisors(A) == [26, 26]
    P = rand(E)
    Q = rand(1:26) * P
    m = disc_log(P, Q)
    @test m * P == Q

    F = GF(101)
    Fx, x = F["x"]
    f = x^3 + 3*x + 99
    F, a = finite_field(f)
    E = elliptic_curve([2*a^2 + 48*a + 27, 89*a^2 + 76*a + 24])
    A, = abelian_group(E)
    @test elementary_divisors(A) == [1031352]
    P = rand(E)
    Q = rand(1:1031352) * P
    m = disc_log(P, Q)
    @test m * P == Q
  end

  @testset "Curves with a point of given order" begin
    # (0, 0) of order exactly N over prime fields, extension fields and
    # characteristics 2 and 3 not dividing N; N beyond 30; the default rng;
    # the exhaustive fallback; the limits
    rng = Random.Xoshiro(1)
    # order exactly N, without counting the points of E
    has_order(P, N) = is_infinite(N * P) &&
                      all(l -> !is_infinite(div(N, l) * P), prime_divisors(N))
    fields = [GF(101), GF(next_prime(ZZ(2)^61)), GF(7, 3), GF(2, 10), GF(3, 7)]
    for N in 2:30, K in fields
      is_divisible_by(ZZ(N), characteristic(K)) && continue
      E, P = elliptic_curve_with_point_of_order(K, N; rng)
      @test base_field(E) === K
      @test has_order(P, N)
    end
    for N in (31, 40), K in fields[1:2]
      E, P = elliptic_curve_with_point_of_order(K, N; rng)
      @test has_order(P, N)
    end
    E, P = elliptic_curve_with_point_of_order(GF(1009), 11)
    @test order(P) == 11
    K = GF(7)
    none = Vector{elem_type(K)}[]
    found = (u, all) -> all && u == K(3) ? [[K(u)]] : none
    @test Hecke._first_curve(found, K, rng) == [K(3)]
    @test Hecke._first_curve((u, all) -> none, K, rng) === nothing
    curve = elliptic_curve_with_point_of_order
    # no curve over F_2 has 13 points or more, by the Hasse bound
    @test_throws ErrorException curve(GF(2), 13)
    # 61 > 2 + 1 + 2 sqrt(2): an error before F_61 is computed
    @test_throws ErrorException curve(GF(2), 61)
    @test !haskey(Hecke._X1_RAW_FORMS, 61)
    @test_throws ArgumentError curve(GF(101), 1)
    @test_throws ArgumentError curve(GF(101), ZZ(2)^70)
    @test_throws ArgumentError curve(GF(7), 14)
    @test_throws ArgumentError curve(GF(2, 3), 6)
  end
end
