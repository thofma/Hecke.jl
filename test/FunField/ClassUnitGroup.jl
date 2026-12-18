import Hecke: divisor

@testset "Function field ideal class and unit groups" begin
  # Check the class quotient, the unit lattice and both map directions.
  kx, x = rational_function_field(GF(5), :x; cached = false)
  ky, y = polynomial_ring(kx, :y; cached = false)

  @testset "Extended constants" begin
    F, a = function_field(y^2 - 2; cached = false)
    O = finite_maximal_order(F)
    U, mU = unit_group(O)
    @test U isa FinGenAbGroup
    @test elementary_divisors(U) == [24]
    @test Hecke.get_attribute(F, :_divisor_class_group) === nothing
    @test mU(preimage(mU, O(a))) == O(a)
    @test preimage(mU, mU(U[1])) == U[1]
    @test_throws ArgumentError preimage(mU, O(F(x)))

    C, mC = class_group(O)
    @test C isa FinGenAbGroup
    @test is_trivial(C)
    I = mC(zero(C))
    @test order(I) === O
    @test isone(I)
    @test preimage(mC, I) == zero(C)
  end

  @testset "Degree-two place at infinity" begin
    F, _ = function_field(y^2 + 2 - inv(x); cached = false)
    O = finite_maximal_order(F)
    C, mC = class_group(O)
    @test elementary_divisors(C) == [2]
    P, _ = only(Hecke.prime_decomposition(O, numerator(x - 3)))
    @test preimage(mC, P) == C[1]
    @test preimage(mC, mC(C[1])) == C[1]

    U, mU = unit_group(O)
    @test elementary_divisors(U) == [4]
    @test preimage(mU, mU(U[1])) == U[1]
  end

  @testset "Ramified place at infinity" begin
    F, _ = function_field(y^2 - x^3 + x; cached = false)
    O = finite_maximal_order(F)
    Oinf = infinite_maximal_order(F)
    _, e = only(Hecke.prime_decomposition(Oinf, gen(base_ring(Oinf))))
    @test e == 2
    U, mU = unit_group(O)
    @test elementary_divisors(U) == [4]
    @test Hecke.get_attribute(F, :_divisor_class_group) === nothing
    @test preimage(mU, mU(U[1])) == U[1]

    C, mC = class_group(O)
    @test elementary_divisors(C) == [2, 4]
    for i in 0:1, j in 0:3
      c = C([i, j])
      @test preimage(mC, mC(c)) == c
    end
    @test preimage(mC, mC(C[1]) * mC(C[2])) == C[1] + C[2]
  end

  @testset "Integral kernel and change of order basis" begin
    F, t = function_field(y^2 - x^2*y - 1; cached = false)
    Ocan = finite_maximal_order(F)
    M = identity_matrix(kx, 2)
    M[2, 1] = x
    O = order(Ocan, M, one(kx))
    @test O !== Ocan

    C, mC = class_group(O)
    @test elementary_divisors(C) == [2, 2]
    for i in 0:1, j in 0:1
      c = C([i, j])
      I = mC(c)
      @test order(I) === O
      @test preimage(mC, I) == c
    end
    I = mC(C[1])
    J = fractional_ideal(I, gen(base_ring(O)) * minimum(I))
    @test !is_integral(J)
    @test preimage(mC, J) == C[1]
    @test preimage(mC, (t + F(2)) * J) == C[1]
    Z = ideal(O, zero(O))
    @test_throws ArgumentError preimage(mC, Z)
    @test_throws ArgumentError preimage(mC, fractional_ideal(Z))
    @test_throws ArgumentError preimage(mC, ideal(Ocan, one(Ocan)))
    @test_throws ArgumentError mC(free_abelian_group(2)[1])

    U, mU = unit_group(O)
    @test elementary_divisors(U) == [4, 0]
    @test parent(mU(U[2])) === O
    @test iszero(divisor(Hecke.data(mU(U[1]))))
    @test mU(U[1])^2 != one(O)
    @test mU(U[1])^4 == one(O)
    Oinf = infinite_maximal_order(F)
    S = [P for (P, _) in Hecke.prime_decomposition(Oinf, gen(base_ring(Oinf)))]
    D = divisor(t)
    @test sort([valuation(D, P) for P in S]) == [-2, 2]
    @test sort(matrix(Hecke._unit_valuation_map(F))[1, :]) == [-2, 2]
    @test abs(preimage(mU, O(t))[2]) == 1
    for e in (-3, 0, 3)
      a = O(F(2) * (e < 0 ? inv(t)^(-e) : t^e))
      u = preimage(mU, a)
      @test abs(u[2]) == abs(e)
      @test mU(u) == a
      @test preimage(mU, mU(U([1, e]))) == U([1, e])
    end
    @test_throws ArgumentError preimage(mU, zero(O))
    @test_throws ArgumentError preimage(mU, O(F(x)))
    @test_throws ArgumentError preimage(mU, Ocan(t))
    @test_throws ArgumentError mU(free_abelian_group(2)[1])

    M[2, 1] = zero(kx)
    M[2, 2] = x
    Ononmax = order(Ocan, M, one(kx))
    @test_throws ArgumentError class_group(Ononmax)
    @test_throws ArgumentError unit_group(Ononmax)
    J = ideal(Ononmax, one(Ononmax))
    @test_throws ArgumentError is_principal_with_data(J)
    @test_throws ArgumentError is_principal_with_data(fractional_ideal(J))
  end

  @testset "Ideal principality with generators" begin
    # Verify generators, their parents, and principality caching.
    F, t = function_field(y^2 - x^2*y - 1; cached = false)
    O = finite_maximal_order(F)
    d = gen(base_ring(O))
    b = O(t + F(2))
    I = divexact(ideal(O, O(d) * b), d)
    @test Hecke.has_princ_gen(I)
    @test I.is_principal == 0
    ok, a = is_principal_with_data(I)
    @test ok
    @test parent(a) === O
    @test ideal(O, a) == I
    @test Hecke.get_attribute(F, :_divisor_class_group) === nothing

    Z = ideal(O, basis_matrix(ideal(O, zero(O))))
    ok, a = is_principal_with_data(Z)
    @test ok
    @test parent(a) === O
    @test iszero(a)
    @test ideal(O, a) == Z
    J = fractional_ideal(Z, d)
    ok, f = is_principal_with_data(J)
    @test ok
    @test parent(f) === F
    @test iszero(f)
    @test f * O == J

    I = ideal(O, [b])
    @test !Hecke.has_princ_gen(I)
    @test degree(divisor(I)) > 0
    ok, a = is_principal_with_data(I)
    @test ok
    @test parent(a) === O
    @test ideal(O, a) == I
    @test I.is_principal == 1
    @test Hecke.has_princ_gen(I)

    C, mC = class_group(O)
    P = mC(C[1])
    J = fractional_ideal(P, d * minimum(P))
    @test !is_integral(J)
    @test is_principal_with_data(J) == (false, one(F))
    @test P.is_principal == 2
    @test is_principal_with_data(P) == (false, one(O))

    M = identity_matrix(kx, 2)
    M[2, 1] = x
    S = order(O, M, one(kx))
    @test S !== O
    I = ideal(S, [S(t + F(2))])
    J = fractional_ideal(S, basis_matrix(I), gen(base_ring(S)))
    @test !is_integral(J)
    ok, f = is_principal_with_data(J)
    @test ok
    @test parent(f) === F
    @test f * S == J
    @test !Hecke.has_princ_gen(I)
    ok, a = is_principal_with_data(I)
    @test ok
    @test parent(a) === S
    @test ideal(S, a) == I
  end

  @testset "Two free generators and trivial constant units" begin
    kx, x = rational_function_field(GF(2), :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    F, t = function_field(y^3 + (1 - x)*y^2 - x*y + 1; cached = false)
    O = finite_maximal_order(F)
    U, mU = unit_group(O)
    @test elementary_divisors(U) == [0, 0]
    B, mB = snf(U)
    b = preimage(mB, preimage(mU, O(t)))
    c = preimage(mB, preimage(mU, O(t + 1)))
    @test abs(b[1]*c[2] - b[2]*c[1]) == 1
    @test mU(mB(b - 2*c)) == O(t * inv(t + 1)^2)
  end
end
