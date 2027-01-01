Qx, x = polynomial_ring(QQ, "x")
K2, a2 = number_field(x^3 - 2, "a1")
K3, (a3,) = number_field([x^3 - 2], "a2")
@testset "Fractional ideal types" begin
  K4, _ = number_field([x^2 - 2, x^2 - 3])
  for K in (K2, K3, K4)
    O = equation_order(K)
    I = fractional_ideal(O, 1)
    @test Hecke.field(O) === K
    @test fractional_ideal(I) === I
    @test (@inferred Hecke.fractional_ideal_type(O)) === typeof(I)
    @test (@inferred Hecke.fractional_ideal_type(typeof(O))) === typeof(I)
  end
end

@testset "Smallest Int fractional ideal exponent" begin
  # The unit ideal keeps all intermediate powers small.
  O = maximal_order(K2)
  U = one(K2)*O
  @test U^typemin(Int) == U
  @test U^ZZ(typemin(Int)) == U
end

@testset "Integral split of a fractional ideal given by a matrix" begin
  # (2 + i)^2 / (2 - i) = (2 + 11i)/5 has valuations 2 and -1 above 5.
  K, a = quadratic_field(-1; cached = false)
  O = maximal_order(K)
  M = QQ[2//5 11//5; -11//5 2//5]
  P = ideal(O, O(2 + a))
  Q = ideal(O, O(2 - a))
  for warm in (false, true)
    I = fractional_ideal(O, M)
    if warm
      basis(I)
      norm(I)
      minimum(I)
    end
    N, D = Hecke.integral_split(I)
    @test N == P^2
    @test D == Q
    @test N + D == ideal(O, 1)
    @test I*D == N
    @test norm(I) == abs(det(M)) == 5
    @test minimum(I) == 25
  end

  I = fractional_ideal(O, M)
  F = FacElem(Dict(I => 1, fractional_ideal(P) => -1))
  @test factor(F) == Dict(P => 1, Q => -1)
  @test norm(F) == 1
end

@testset "Fractional ideal equality with zero or different orders" begin
  # Equal coordinate matrices can represent different ambient lattices.
  K, a = quadratic_field(-1; cached = false)
  O = maximal_order(K)
  R = order(K, [one(K), 2a])
  I = fractional_ideal(O, 1)
  Z = fractional_ideal(O, 0)
  @test I != Z
  @test Z != I
  @test Z == fractional_ideal(O, ideal(O, 0), 2)

  J = fractional_ideal(R, 1)
  @test basis_matrix(J) == basis_matrix(I)
  @test J != I
  @test I != J
end

@testset "Fractional ideal bases and conversions" begin
  # The matrix and generator descriptions both give (3/2) in Z[i].
  K, a = quadratic_field(-1; cached = false)
  O = maximal_order(K)
  R = order(K, [one(K), 2a])
  A = ideal(O, 3)
  I = fractional_ideal(O, ZZ[3 0; 0 3], 2)
  @test occursin("//2", sprint(show, I))
  @test occursin("Z-basis", sprint(show, MIME"text/plain"(), I))
  @test occursin("Set of fractional ideals", sprint(show, parent(I)))
  @test Hecke.parent_type(typeof(I)) === typeof(parent(I))
  @test basis_matrix_inverse(I) == QQ[2//3 0; 0 2//3]
  @test I == fractional_ideal(O, 3//2)
  Ic = copy(I)
  @test basis_matrix(Ic) == basis_matrix(I)
  @test basis_matrix(Hecke.FakeFmpqMat, Ic; copy = false) !==
        basis_matrix(Hecke.FakeFmpqMat, I; copy = false)
  @test Hecke.is_consistent(I)
  @test I == O * QQ(3, 2)
  @test one(I) == ideal(O, 1)
  @test one(parent(I)) == ideal(O, 1)
  @test I + ideal(O, 0) == I
  Z = fractional_ideal(O, 0)
  @test I + Z == Z + I == I
  @test A + Z == A
  @test I*(1 + a) == (1 + a)*I == fractional_ideal(O, K(3//2)*(1 + a))
  @test A*(1 + a) == (1 + a)*A == fractional_ideal(O, 3*(1 + a))
  @test fractional_ideal(O, [K(2), K(0), K(3//2)]) == fractional_ideal(O, 1//2)
  @test iszero(fractional_ideal(O, elem_type(K)[]))
  @test I // K(3) == fractional_ideal(O, K(1//2))
  @test A // I == fractional_ideal(O, 2)
  @test parent(A)(fractional_ideal(A)) == A
  @test_throws ErrorException parent(A)(I)
  @test A != I
  @test evaluate(ideal(O, FacElem(K(3//2)))) == I
  @test basis_matrix(fractional_ideal(R, A)) == QQ[3 0; 0 3//2]
  @test A != fractional_ideal(R, 3)
  J = Hecke._as_fractional_ideal_of_smaller_order(R, I)
  @test basis_matrix(J) == QQ[3//2 0; 0 3//4]
  @test J*O == I

  P = only(prime_ideals_over(O, 2))
  Q = only(prime_ideals_over(O, 3))
  @test Hecke.is_prime_known(fractional_ideal(P))
  @test factor(I) == Dict(P => -2, Q => 1)
  @test_throws ErrorException factor(fractional_ideal(O, 0))
end

@testset "Fractional ideal coprime witness" begin
  # The first basis vector of the other prime over 5 is divisible by P.
  K, _ = quadratic_field(-1; cached = false)
  O = maximal_order(K)
  P, Q = prime_ideals_over(O, 5)
  I = fractional_ideal(Q)
  @test valuation(first(basis(I)), P) == 1
  a = Hecke.coprime_to(I, P)
  @test a in I
  @test valuation(a, P) == 0
end

@testset "Non-simple ideal scaling and membership" begin
  L, _ = quadratic_field(-1)
  OL = maximal_order(L)
  for polys in ([x^2 + 5], [x^2 + 5, x^2 + 7])
    K, a = number_field(polys)
    for O in (equation_order(K), maximal_order(K))
      I = ideal(O, 2, O(1 + a[1]))
      if Hecke.is_maximal_known_and_maximal(O)
        Hecke.assure_2_normal(I)
      end
      for A in (I, ideal(O, basis_matrix(I)))
        for n in (1, -1, 2, -3)
          for B in (A*n, n*A, A*ZZ(n), ZZ(n)*A)
            @test basis_matrix(B) == abs(n)*basis_matrix(A)
            @test norm(B) == abs(n)^degree(K)*norm(A)
          end
        end
        @test iszero(A*0)
        @test iszero(ZZ(0)*A)
        @test A*O(2) == A*2
        @test O(2)*A == A*2
      end
      J = fractional_ideal(O, I, 2)
      @test basis_matrix(Hecke.simplify(J*K(2))) == basis_matrix(I)
      @test K(2) in I
      @test !(K(1) in I)
      @test K(1) in J
      @test !(K(1//2) in J)
      @test O(1) in J
      @test 1 in J
      @test ZZ(1) in J
      @test_throws ArgumentError L(1) in I
      @test_throws ArgumentError L(1) in J
      @test_throws ArgumentError OL(1)*I
      @test_throws ArgumentError I*OL(1)
      for b in basis(I)
        @test b in I
        @test b//2 in J
      end
    end
  end
end

@testset "Fractional ideals for $K1" for (K1, a1) in [(K2, a2), (K3, a3)]
  O1 = order(K1, Hecke.FakeFmpqMat(ZZ[1 0 0; 0 2 0; 0 0 4], one(ZZ)))

  i = ideal(O1, O1(2*a1))

  @testset "Construction" begin
    I = @inferred fractional_ideal(O1, i)
    @test basis_matrix(Hecke.FakeFmpqMat, I) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(1))
    @test basis_mat_inv(Hecke.FakeFmpqMat, I) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(16))

    J = @inferred fractional_ideal(O1, i, 2)
    @test basis_matrix(Hecke.FakeFmpqMat, J) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_mat_inv(Hecke.FakeFmpqMat, J) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(8))

    K = @inferred fractional_ideal(O1, ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test isdefined(K, :basis_matrix)
    @test basis_matrix(Hecke.FakeFmpqMat, K) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_mat_inv(Hecke.FakeFmpqMat, K) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(8))

    L = @inferred fractional_ideal(O1, Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2)))
    @test L.basis_matrix == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_matrix(Hecke.FakeFmpqMat, L) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_mat_inv(Hecke.FakeFmpqMat, L) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(8))

    LL = @inferred fractional_ideal(O1, QQ[8 0 0; 0 1//2 0; 0 0 1//2])
    @test LL.basis_matrix == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_matrix(Hecke.FakeFmpqMat, LL) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_mat_inv(Hecke.FakeFmpqMat, LL) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(8))

    M = @inferred fractional_ideal(O1, 2*a1//2)
    @test basis_matrix(Hecke.FakeFmpqMat, M) == Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
    @test basis_mat_inv(Hecke.FakeFmpqMat, M) == Hecke.FakeFmpqMat(ZZ[1 0 0; 0 16 0; 0 0 16], ZZRingElem(8))

    @test J == K
    @test K == L
    @test L == M
    @test M == J

    I = fractional_ideal(O1, K1(2))
    @test I == fractional_ideal(O1, 2)
    @test I == fractional_ideal(O1, ZZ(2))
    @test I == fractional_ideal(O1, O1(2))
    @test I == fractional_ideal(O1, BigInt(2))
  end

  J = fractional_ideal(O1, i, 2)
  K = fractional_ideal(O1, ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2))
  L = fractional_ideal(O1, Hecke.FakeFmpqMat(ZZ[16 0 0; 0 1 0; 0 0 1], ZZRingElem(2)))
  M = fractional_ideal(O1, 2*a1//2)

  @testset "Basis" begin
    b = @inferred basis(J)
    @test b == [ K1(8), a1, 2*a1^2 ]
    b = @inferred basis(K)
    @test b == [ K1(8), a1, 2*a1^2 ]
    b = @inferred basis(L)
    @test b == [ K1(8), a1, 2*a1^2 ]
    b = @inferred basis(M)
    @test b == [ K1(8), a1, 2*a1^2 ]

    b = basis(J)
    @test b !== basis(J)
    @test basis(J, copy = false) === basis(J, copy = false)
  end

  @testset "Norm" begin
    b = @inferred norm(J)
    @test b == QQ(16, 2^3)
  end

  @testset "Ring of multipliers" begin
    i = ideal(O1, ZZ[2 0 0; 0 1 0; 0 0 1])
    N = @inferred ring_of_multipliers(i)

    @test basis_matrix(N) == QQMatrix(Hecke.FakeFmpqMat(ZZ[1 0 0; 0 2 0; 0 0 2], ZZRingElem(1)))
  end

  @testset "Denominator" begin
    # This was once a bug found by Johannes
    @testset begin
      R, x = polynomial_ring(QQ, "x")
      K, a = number_field(x, "a")
      O = maximal_order(K)
      I = Hecke.AbsSimpleNumFieldOrderFractionalIdeal(ideal(O, O(2)), ZZRingElem(2))
      @test denominator(I) == ZZRingElem(2)
      basis_matrix(Hecke.FakeFmpqMat, I)
      @test denominator(I) == ZZRingElem(2)
    end
  end

  let
    K, = quadratic_field(-1, cached = false)
    OK = maximal_order(K)
    I = zero(K) * OK
    @test basis_matrix(I) == zero_matrix(ZZ, 0, 2)
    @test basis(I) == elem_type(K)[]
    @test is_zero(I)
    I = one(K) * OK
    @test !is_zero(K)
  end

  # zero ideals constructed from basis matrices, #2377
  let
    K, = quadratic_field(-1, cached = false)
    O = equation_order(K)
    for I in (fractional_ideal(O, zero_matrix(QQ, 2, 2)),
              fractional_ideal(O, zero_matrix(ZZ, 2, 2)))
      @test basis_matrix(I) == zero_matrix(QQ, 0, 2)
      @test is_zero(I)
    end
  end

  # hashing
  let
    K, = quadratic_field(-1, cached = false)
    OK = maximal_order(K)
    I = zero(K) * OK
    @test parent(I) == parent(zero(K) * OK)
    @test hash(parent(I)) == hash(parent(zero(K) * OK))
  end

  # principality testing for non-maximal orders #1833
  let
    _, x = QQ[:x]
    O = equation_order(x^2 - 5)
    fl, a = is_principal_with_data(fractional_ideal(O, [one(number_field(O))]))
    @test fl && (a*O == 1*O)
  end

  let # printing
    Qx, x = polynomial_ring(QQ, "x")
    K, a = number_field(x^3 - 2, "a")
    O = equation_order(K)
    @test sprint(show, K(2)*O) isa String
    @test sprint(show, "text/plain", 2*O) isa String
    @test sprint(show, K(2)*O + K(4)*O) isa String
    @test sprint(show, "text/plain", K(2)*O + K(4)*O) isa String

    OK = maximal_order(K)
    p = prime_decomposition(OK, 2)[1][1]
    @test sprint(show, fractional_ideal(p, ZZ(3))) isa String
    @test sprint(show, "text/plain", fractional_ideal(p, ZZ(3))) isa String
  end

  let # subset
    Qx, x = polynomial_ring(QQ, "x")
    K, a = number_field(x^3 - 2, "a")
    O = maximal_order(K)
    @test is_subset(K(0) * O, K(1) * O)
    @test !is_subset(K(1) * O, K(0) * O)
    @test is_subset(K(0) * O, K(0) * O)
    @test is_subset(K(2) * O, K(1) * O)
    @test is_subset(K(4) * O, K(2) * O)
    @test !is_subset(K(4) * O, K(3) * O)
  end
end

@testset "Fractional ideal Trace" begin
  x = polynomial_ring(QQ, "x")[2]
  K, t = number_field(x^2 - 2, :t)
  O = maximal_order(K)

  @test @inferred tr(K(1) * O) == 2
  @test @inferred tr(K(1//2) * O) == 1
  @test @inferred tr(K(1//4) * O) == 1//2
  @test @inferred tr(inv(different(O))) == 1

  K, t = number_field(x^2 + 23, :t)
  O = maximal_order(K)
  @test @inferred tr(inv(different(O))) == 1
  @test @inferred tr(ideal(O, 1)//2) == 1//2
  @test @inferred tr(ideal(O, 3)//2) == 3//2

  @test @inferred tr(K(0) * O) == 0
  @test @inferred tr(ideal(O, 0)//2) == 0
end

@testset "Fractional ideal is_power" begin
  # maximal exponent e and root r with r^e == J, numerator and denominator
  x = polynomial_ring(QQ, "x")[2]
  K, a = number_field(x^2 + 5, :a)
  OK = maximal_order(K)
  P = prime_ideals_over(OK, 2)[1]
  Q = prime_ideals_over(OK, 3)[1]
  for (J, e0) in [(ideal(OK, 4)//9, 2), (ideal(OK, 8)//3, 1),
                  (P^6//Q^4, 2), (P^3//1, 3), (ideal(OK, 1)//27, 3),
                  (P*Q//5, 1), (ideal(OK, 1)//1, 0)]
    e, r = is_power(J)
    @test e == e0
    @test r^e == J
  end
end

@testset "Fractional ideal == factored ideal" begin
  # comparison in both orders gives the same, correct answer
  x = polynomial_ring(QQ, "x")[2]
  K, a = number_field(x^2 + 5, :a)
  OK = maximal_order(K)
  I = ideal(OK, 2)
  P = prime_ideals_over(OK, 3)[1]
  B = FacElem([I], ZZRingElem[1])
  C = FacElem([I, P], ZZRingElem[1, -1])
  for (A, D, res) in [(fractional_ideal(OK, I), B, true), (I//3, B, false),
                      (fractional_ideal(OK, P), B, false), (I//P, C, true),
                      (fractional_ideal(OK, I), C, false)]
    @test (A == D) == res
    @test (D == A) == res
  end
end
