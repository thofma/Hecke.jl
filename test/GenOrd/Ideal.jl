@testset "Ideals for orders over general PID" begin
  # Here we test basic ideal operations.
  # Function fields are the main use case for GenOrd.
  # We also add tests for other settings where GenOrd is not normally used,
  #   to make sure our implementation is robust enough to handle a general PID.

  # Builds a non-equation order whose first basis vector isn't 1, to exercise corner cases.
  # The lattice itself is unchanged (unimodular change of basis),
  #   so norms and minima match those in Omax
  function create_order_with_nontrivial_basis(Omax)
    K = base_field(Omax.F)
    T = identity_matrix(K, degree(Omax.F))
    T[1, 2] = one(K)
    O = Hecke.GenOrd(Omax, T, one(K))
    @assert !is_equation_order(O)
    @assert !isone(basis(O, copy = false)[1])
    return O
  end

  function check_ideal_norm_min(I, expected_norm, expected_min)
    @test AbstractAlgebra.is_lower_triangular(basis_matrix(I))
    @test divides(norm(I), minimum(I))[1]
    @test @inferred(norm(I)) == Hecke._make_canonical_in(order(I), expected_norm)
    @test @inferred(minimum(I)) == Hecke._make_canonical_in(order(I), expected_min)
  end

  function check_prime_2elem(P, expected_f, expected_e)
    @test inertia_degree(P) == expected_f
    @test ramification_index(P) == expected_e
    @test Hecke.has_2_elem(P)
    @test Hecke.has_2_elem_normal(P)
    @test ideal(order(P), P.gen_one, P.gen_two) == P
    @test 1 == @inferred valuation(ideal(order(P), P.gen_two), P)
  end

  function check_prime_2elem_single_above(O, a, expected_f, expected_e)
    pd = @inferred prime_decomposition(O, base_ring(O)(a))
    @test length(pd) == 1
    P, e = first(pd)
    @test e == expected_e
    check_prime_2elem(P, expected_f, expected_e)
  end

  function test_containment_common(O, a, t)
    L = Hecke.field(O)

    a = O(a)
    I = ideal(O, a)
    Ifrac = fractional_ideal(I)

    for v in (a, a * O(t), O(0))
      @test v in I
      @test v in Ifrac
    end
    for v in (O(1), O(t))
      @test !(v in I)
      @test !(v in Ifrac)
    end

    Iinv = inv(I)
    for v in (zero(L), one(L), L(a), L(1)//L(a))
      @test v in Iinv
    end
    @test a in Iinv

    @test !(L(1)//L(a)^2 in Iinv)

    # In a local ring O.R, units are everything coprime to the prime, so this test doesnt make sense
    # Similar in KInftyRing: this is localization
    if !isa(O.R, LocalizedEuclideanRing) && !isa(O.R, KInftyRing)
      @test !(L(1)//L(t) in Iinv)
    end
  end

  function test_colon_common_ideal(O, I)
    L = Hecke.field(O)
    U = ideal(O, one(O))
    @test Hecke.colon(I, U) == fractional_ideal(I)
    @test one(L) in Hecke.colon(I, I)
    @test Hecke.colon(U, I) * I == U

    I = fractional_ideal(I)
    U = fractional_ideal(U)
    @test Hecke.colon(I, U) == I
    @test Hecke.colon(U, I) * I == U
  end

  function test_ideal_inv(O, I)
    U = ideal(O, one(O))
    J = inv(I)

    @test J == colon(U, I)  # agrees with colon
    @test is_one(I * J)     # defining property: A * A^{-1} = O
    @test inv(J) == I

    # this is implementation check (not mathematical or "visible" contract)
    # ensure that we indeed apply optimized routines correctly
    if I isa Hecke.GenOrdIdl
      if Hecke.has_princ_gen(I)
        @test isdefined(J, :num) && Hecke.has_princ_gen(numerator(J; copy = false))
      elseif Hecke.is_maximal_known_and_maximal(O) && Hecke.has_2_elem_normal(I)
        @test isdefined(J, :num) && Hecke.has_2_elem_normal(numerator(J; copy = false))
      end
    end
  end

  function test_frac_ideal_inv(O, I_list)
    for I in I_list
      test_ideal_inv(O, I)
    end
  end

  function test_ideal_inv_2elem_normal(O, p_list)
    I = ideal(O, one(O))
    @test Hecke.has_princ_gen(I)

    for p in p_list
      P = prime_decomposition(O, p)[1][1]
      @test Hecke.has_2_elem_normal(P)
      P_is_principal = Hecke.has_princ_gen(P)

      test_ideal_inv(O, P)

      Pe = P^3
      @test (P_is_principal ? Hecke.has_princ_gen(Pe) : Hecke.has_2_elem_normal(Pe))
      test_ideal_inv(O, Pe)

      I = I*Pe
      @test Hecke.has_princ_gen(I) || Hecke.has_2_elem_normal(I)
      test_ideal_inv(O, I)
    end
  end

  function test_intersect_common(O, A, B)
    U = ideal(O, one(O))
    Z = ideal(O, zero(O))

    C = @inferred intersect(A, B)
    @test C == intersect(B, A)

    # contained in both, and contains the product
    @test C + A == A
    @test C + B == B
    @test A*B + C == C

    # degenerate arguments
    @test intersect(A, U) == A
    @test intersect(U, A) == A
    @test is_zero(intersect(A, Z))
    @test is_zero(intersect(Z, A))
    @test intersect(A, A) == A

    if Hecke.is_maximal_known_and_maximal(O)
      @test C*(A + B) == A*B
    end
  end

  function test_intersect_common_frac(O, A, B)
    n = degree(O)
    R = base_ring(O)
    Z = fractional_ideal(O, zero_matrix(R, n, n), one(R))

    C = @inferred intersect(A, B)
    @test C == intersect(B, A)

    # contained in both (contains the product is guaranteed only for integral ideals)
    @test C + A == A
    @test C + B == B

    # degenerate arguments
    @test is_zero(intersect(A, Z))
    @test is_zero(intersect(Z, A))
    @test intersect(A, A) == A

    if Hecke.is_maximal_known_and_maximal(O)
      @test C*(A + B) == A*B
      @test C == inv(inv(A) + inv(B))
    end
  end

  test_colon_common(O, p) = test_colon_common_ideal(O, ideal(O, O(p)))

  @testset "over F_2(x)" begin
    kx, x = rational_function_field(GF(2), :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    L, t = function_field(y^3 - x^3 - 1; cached = false)
    Ofin = finite_maximal_order(L)
    Oinf = infinite_maximal_order(L)

    @testset "norm/min: finite maximal order" begin
      I = ideal(Ofin, representation_matrix(Ofin(x^2 + 1)))
      @test I == ideal(Ofin, Ofin(x^2 + 1))

      a = Ofin(x^3 + y^2)
      I = ideal(Ofin, a)
      check_ideal_norm_min(I, norm(a), norm(a)) # x^3 + y^2 is irreducible

      I = ideal(Ofin, x*y, Ofin(x^2))
      check_ideal_norm_min(I, x^3, x)
    end

    @testset "norm/min: finite non-equation order" begin
      OL = create_order_with_nontrivial_basis(Ofin)
      @assert !is_equation_order(OL)
      a = OL(x^3 + y^2)
      I = ideal(OL, a)
      check_ideal_norm_min(I, norm(a), norm(a)) # x^3 + y^2 is irreducible

      I = ideal(OL, x*y, OL(x^2))
      check_ideal_norm_min(I, x^3, x)

      I = ideal(OL, OL(x^2 + x + 1))
      Imax = ideal(Ofin, Ofin(x^2 + x + 1))
      check_ideal_norm_min(I, @inferred(norm(Imax)), @inferred(minimum(Imax)))

      I = ideal(OL, x, OL(y + 1))
      Imax = ideal(Ofin, x, Ofin(y + 1))
      check_ideal_norm_min(I, @inferred(norm(Imax)), @inferred(minimum(Imax)))
    end

    @testset "norm/min: infinite maximal order" begin
      I = ideal(Oinf, 3//x^2)
      check_ideal_norm_min(I, 1//x^6, 1//x^2)

      I = ideal(Oinf, L(x^2)//t^3)
      check_ideal_norm_min(I, norm(Oinf(L(x^2)//t^3)), 1//x)
    end

    @testset "prime decomposition" begin
      check_prime_2elem_single_above(Ofin, x + 1, 1, 3)
      check_prime_2elem_single_above(Ofin, x^2 + x + 1, 1, 3)
      check_prime_2elem_single_above(Ofin, x^4 + x + 1, 3, 1)

      # modulo x: y^3 - x^3 - 1 = (y+1)(y^2+y+1)
      pd = @inferred prime_decomposition(Ofin, Ofin.R(x))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        f_expected = degree(numerator(data(P.gen_two)))
        check_prime_2elem(P, f_expected, 1)
      end

      pd = @inferred prime_decomposition(Oinf, Oinf.R(1//x))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        f_expected = (norm(P) == 1//x ? 1 : 2)
        check_prime_2elem(P, f_expected, 1)
      end

      let (L, t) = function_field(y^3 - x - 1; cached = false),
          Ofin = finite_maximal_order(L),
          Oinf = infinite_maximal_order(L)
        check_prime_2elem_single_above(Ofin, x + 1, 1, 3)
        check_prime_2elem_single_above(Ofin, x^2 + x + 1, 3, 1)

        # modulo x: y^3 - x - 1 = (y+1)(y^2+y+1)
        pd = @inferred prime_decomposition(Ofin, Ofin.R(x))
        @test length(pd) == 2
        for (P, e) in pd
          @test e == 1
          f_expected = degree(numerator(data(P.gen_two)))
          check_prime_2elem(P, f_expected, 1)
        end

        pd = @inferred prime_decomposition(Ofin, Ofin.R(x^4 + x^3 + 1))
        @test length(pd) == 3
        for (P, e) in pd
          @test e == 1
          check_prime_2elem(P, 1, 1)
        end

        check_prime_2elem_single_above(Oinf, 1//x, 1, 3)
      end
    end

    @testset "containment" begin
      test_containment_common(Ofin, x^4 + x + 1, t)
      test_containment_common(Oinf, 1//(x^4 + x + 1), 1//t)
    end

    @testset "colon" begin
      test_colon_common(Ofin, x^4 + x + 1)
      test_colon_common(Ofin, t + x^4)
      test_colon_common_ideal(Ofin, ideal(Ofin, [Ofin(t), Ofin(x+1)]) * ideal(Ofin, Ofin(t + x^2)))
      test_colon_common(Oinf, 1//(t + x^4))
    end

    @testset "ideal inv" begin
      O = Ofin
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (numerator(x+1), numerator(x^2+x+1), numerator(x^3+x+1)))
      O = Oinf
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (O.R(1//x), O.R(1//(x+1))))
    end

    @testset "intersect" begin
      O = Ofin
      P = prime_decomposition(O, O.R(x^4 + x^3 + 1))[1][1]
      Q = prime_decomposition(O, O.R(x^2 + x + 1))[1][1]
      test_intersect_common(O, P^2*Q, P*Q^2)
      I, J = fractional_ideal(P, O.R(x)), fractional_ideal(Q, O.R(x^4+1))
      test_intersect_common_frac(O, I, J)
      I = fractional_ideal(O, basis_matrix(P; copy = false), O.R(x))
      J = fractional_ideal(O, basis_matrix(Q; copy = false), O.R(x^4+1))
      test_intersect_common_frac(O, I, J)

      O = Oinf
      N1, N2 = 1//(x^2*t), 1//t^2
      test_intersect_common(O, ideal(O, N1), ideal(O, N2))
      I = fractional_ideal(O, basis_matrix(ideal(O, N1); copy = false), O.R(1//(x + 1)))
      J = fractional_ideal(O, basis_matrix(ideal(O, N2); copy = false), O.R(1//x))
      test_intersect_common_frac(O, I, J)
    end
  end

  @testset "over Q(x) with non-monic defining polynomial" begin
    kx, x = rational_function_field(QQ, :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    L, t = function_field(x^3 + x^2 + x*y^3 - x*y^2 + y^2 - y; cached = false)

    Ofin = finite_maximal_order(L)
    Oinf = infinite_maximal_order(L)

    @testset "norm/min" begin
      I = ideal(Ofin, x*t)
      check_ideal_norm_min(I, x^5 + x^4, x^4 + x^3)

      I = ideal(Oinf, 3//(x^2*t^2))
      check_ideal_norm_min(I, 1//x^10, 1//x^4)
    end

    @testset "prime decomposition" begin
      # <x + 1> = <x + 1, x*y> * <x + 1, x*y + 1>^2
      pd = @inferred prime_decomposition(Ofin, Ofin.R(x + 1))
      @test length(pd) == 2
      for (P, e) in pd
        if e == 1
          check_prime_2elem(P, 1, 1)
        else
          check_prime_2elem(P, 1, 2)
        end
      end

      # x^2 + 2 is inert
      check_prime_2elem_single_above(Ofin, x^2 + 2, 3, 1)
    end

    @testset "containment" begin
      test_containment_common(Ofin, x^2 + x*t + 1, x*t)
      test_containment_common(Oinf, 1//(x^2 + x*t + 1), 1//(x*t))
    end

    @testset "colon" begin
      test_colon_common(Ofin, x^2 + 2)
      test_colon_common(Ofin, t*x + x^2)
      test_colon_common_ideal(Ofin, ideal(Ofin, [Ofin(t*x), Ofin(x+1)]) * ideal(Ofin, Ofin(x^2+2)))
      test_colon_common(Oinf, 1//(t*x + x^2))
    end

    @testset "ideal inv" begin
      O = Ofin
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (numerator(x+1), numerator(x^2+x+1), numerator(x^3+x+1)))
      O = Oinf
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (O.R(1//x), O.R(1//(x+3)), O.R(1//(2*x+25))))
    end

    @testset "intersect" begin
      O = Ofin
      pd = @inferred prime_decomposition(O, O.R(x + 1))
      P, Q = pd[1][1], pd[2][1]
      test_intersect_common(O, P^2*Q, P*Q^2)
      I, J = fractional_ideal(P, O.R(x)), fractional_ideal(Q, O.R(x+2))
      test_intersect_common_frac(O, I, J)
      I = fractional_ideal(O, basis_matrix(P; copy = false), O.R(x))
      J = fractional_ideal(O, basis_matrix(Q; copy = false), O.R(x^4+1))
      test_intersect_common_frac(O, I, J)

      O = Oinf
      N1, N2 = 1//(t*x + x^2), 1//(t*x)
      test_intersect_common(O, ideal(O, N1), ideal(O, N2))
      I = fractional_ideal(O, basis_matrix(ideal(O, N1); copy = false), O.R(1//(2*x+25)))
      J = fractional_ideal(O, basis_matrix(ideal(O, N2); copy = false), O.R(1//(x+3)))
      test_intersect_common_frac(O, I, J)
    end
  end

  @testset "over Q(x)" begin
    kx, x = rational_function_field(QQ, :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    L, t = function_field(y^2 - x^3 - x^2; cached = false)

    Ofin = finite_maximal_order(L)
    Oinf = infinite_maximal_order(L)

    @testset "norm/min: finite maximal order" begin
      I = ideal(Ofin, L(y)//L(x))
      check_ideal_norm_min(I, x + 1, x + 1)
      @test is_prime(I)
    end

    @testset "containment" begin
      test_containment_common(Ofin, x^2 + 1, t)
      test_containment_common(Oinf, 1//(x^2 + 1), 1//t)
    end

    @testset "colon" begin
      test_colon_common(Ofin, x^2 + 1)
      test_colon_common(Ofin, t*x + x^2)
      test_colon_common_ideal(Ofin, ideal(Ofin, [Ofin(t), Ofin(x+1)]) * ideal(Ofin, Ofin(x^2+2)))
      test_colon_common(Oinf, 1//(t*x + x^2))
    end

    @testset "ideal inv" begin
      O = Ofin
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (numerator(x+1), numerator(x^2+x+1), numerator(x^3+x+1)))
      O = Oinf
      test_frac_ideal_inv(O, (t*O, (t + 1)*O, (1//x)*(t*O), (x//(x + 1))*(t*O)))
      test_ideal_inv_2elem_normal(O, (O.R(1//x), O.R(1//(x+3)), O.R(1//(2*x+25))))
    end

    @testset "intersect" begin
      O = Ofin
      pd = @inferred prime_decomposition(O, O.R(x^3 + x^2 - 1))
      P, Q = pd[1][1], pd[2][1]
      test_intersect_common(O, P^2*Q, P*Q^2)
      I, J = fractional_ideal(P, O.R(x)), fractional_ideal(Q, O.R(x+2))
      test_intersect_common_frac(O, I, J)
      I = fractional_ideal(O, basis_matrix(P; copy = false), O.R(x))
      J = fractional_ideal(O, basis_matrix(Q; copy = false), O.R(x^4+1))
      test_intersect_common_frac(O, I, J)

      O = Oinf
      N1, N2 = 1//(t*x + x^2), 1//(t*x)
      test_intersect_common(O, ideal(O, N1), ideal(O, N2))
      I = fractional_ideal(O, basis_matrix(ideal(O, N1); copy = false), O.R(1//(2*x+25)))
      J = fractional_ideal(O, basis_matrix(ideal(O, N2); copy = false), O.R(1//(x+3)))
      test_intersect_common_frac(O, I, J)
    end
  end

  @testset "over number field" begin
    x = gen(Hecke.Globals.Qx)
    K, a = number_field(x^2 - 2, :a)
    # NOTE: Hecke.integral_closure(ZZ,K) will go through number fields
    # NOTE: Hecke.GenOrd(ZZ, K) will not set maximal order flag
    OK = Hecke._integral_closure(ZZ, K)

    @testset "norm/min: maximal order" begin
      check_ideal_norm_min(ideal(OK, ZZ(3)), 9, 3)
      check_ideal_norm_min(ideal(OK, ZZ(2), OK(a)), 2, 2)
      check_ideal_norm_min(ideal(OK, ZZ(2)), 4, 2)
    end

    @testset "norm/min: non-equation order" begin
      let OK = create_order_with_nontrivial_basis(OK)
        @assert !is_equation_order(OK)
        check_ideal_norm_min(ideal(OK, ZZ(3)), 9, 3)
        check_ideal_norm_min(ideal(OK, ZZ(2), OK(a)), 2, 2)
        check_ideal_norm_min(ideal(OK, ZZ(2)), 4, 2)
      end
    end

    @testset "norm/min: with non-monic defining polynomial" begin
      let (K, a) = number_field(2*x^2 - 4, :a), OK = Hecke.GenOrd(ZZ, K)
        @assert !is_equation_order(OK)
        check_ideal_norm_min(ideal(OK, ZZ(3)), 9, 3)
        check_ideal_norm_min(ideal(OK, ZZ(2), OK(2*a)), 2, 2)
        check_ideal_norm_min(ideal(OK, ZZ(2)), 4, 2)
      end
    end

    @testset "prime decomposition" begin
      check_prime_2elem_single_above(OK, 3, 2, 1)
      check_prime_2elem_single_above(OK, 2, 1, 2)

      pd = @inferred prime_decomposition(OK, ZZ(7))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        check_prime_2elem(P, 1, 1)
      end

      # Currently GenOrd's prime decomposition does not work with
      #   number fields defined by non-monic polynomials,
      #   since the Lenstra order is a sub-order of the equation order.
    end

    @testset "containment" begin
      test_containment_common(OK, ZZ(3), ZZ(5))
    end

    @testset "colon" begin
      test_colon_common(OK, 3)
      test_colon_common(OK, 15)
      test_colon_common_ideal(OK, ideal(OK, [OK(a*2), OK(4)]) * ideal(OK, 15))

      A = K(QQ(2, 3))*OK
      U = fractional_ideal(ideal(OK, one(OK)))
      @test Hecke.colon(A, U) == A
      @test Hecke.colon(U, A) * A == U
    end

    @testset "ideal inv" begin
      test_frac_ideal_inv(OK, (a*OK, (a + 1)*OK, ((a//ZZ(3))*OK)))
      test_ideal_inv_2elem_normal(OK, (ZZ(2), ZZ(3), ZZ(5), ZZ(7)))
    end

    @testset "intersect" begin
      P = prime_decomposition(OK, ZZ(2))[1][1]
      Q = prime_decomposition(OK, ZZ(7))[1][1]
      test_intersect_common(OK, P^2*Q, P*Q^2)
      test_intersect_common_frac(OK, fractional_ideal(P, ZZ(3)), fractional_ideal(Q, ZZ(5)))
    end
  end

  @testset "over number field localized at prime" begin
    x = gen(Hecke.Globals.Qx)
    K, a = number_field(x^2 - 2, :a)

    @testset "split (p = 7)" begin
      R = Hecke.localization(ZZ, 7; cached = false)
      OK = integral_closure(R, K)

      check_ideal_norm_min(ideal(OK, R(7)),             R(49), R(7))
      check_ideal_norm_min(ideal(OK, R(7), OK(a - 3)),  R(7),  R(7))

      pd = @inferred prime_decomposition(OK, R(7))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        check_prime_2elem(P, 1, 1)
      end

      test_containment_common(OK, R(7), R(5))
      test_colon_common_ideal(OK, ideal(OK, R(7), OK(a - 3)))
      test_frac_ideal_inv(OK, (a*OK, (a + 1)*OK, (a//49)*OK))
    end

    @testset "inert (p = 3)" begin
      R = Hecke.localization(ZZ, 3; cached = false)
      OK = integral_closure(R, K)

      check_ideal_norm_min(ideal(OK, R(3)), R(9), R(3))
      check_prime_2elem_single_above(OK, R(3), 2, 1)

      test_containment_common(OK, R(3), R(5))
      test_colon_common(OK, R(3))
      test_frac_ideal_inv(OK, (a*OK, (a + 1)*OK, (a//3)*OK))
    end

    @testset "ramified (p = 2)" begin
      R = Hecke.localization(ZZ, 2; cached = false)
      OK = integral_closure(R, K)

      check_ideal_norm_min(ideal(OK, R(2)),          R(4), R(2))
      check_ideal_norm_min(ideal(OK, R(2), OK(a)),   R(2), R(2))

      check_prime_2elem_single_above(OK, R(2), 1, 2)

      test_containment_common(OK, R(2), R(5))
      test_colon_common_ideal(OK, ideal(OK, R(2), OK(a)))
      test_frac_ideal_inv(OK, (a*OK, (a + 1)*OK, (a//16)*OK))
    end
  end

  # We have plenty of tests for usual prime decomposition above
  # In here we test "hard" cases:
  # - Kummer-Dedekind with only locally nice generator
  # - index divisor (or not-nice polynomial) finding normal two generators form
  # We also test degree limits
  @testset "Prime Decomposition" begin
    @testset "over F_7(x) with non-integral defining polynomial" begin
      kx, x = rational_function_field(GF(7), :x; cached = false)
      ky, y = polynomial_ring(kx, :y; cached = false)
      L, t = function_field(y^2 - (x + 1)//x; cached = false)
      Ofin = finite_maximal_order(L)
      Oinf = infinite_maximal_order(L)

      @test !(t in Ofin) # t has a pole at x = 0, so it is not integral there

      Rfin = base_ring(Ofin)
      pd = @inferred prime_decomposition(Ofin, Rfin(x - 1))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        check_prime_2elem(P, 1, 1)
        @test P.gen_two in Ofin
      end
      @test prod(P^e for (P, e) in pd) == ideal(Ofin, Rfin(x - 1))

      check_prime_2elem_single_above(Ofin, x, 1, 2)

      @testset "non-maximal sub-order: index divisor at det denominator" begin
        # Sub-order with basis [1, w], w = x^2*(x-1)*t. It is closed under
        #   multiplication since w^2 = x^3*(x-1)^2*(x+1) in Rfin, hence an order.
        # It is non-maximal at x-1 (and x): det(basis_matrix_inverse(O))
        #   = 1//(x^2*(x-1)), so both x and x-1 divide the *denominator* of the index,
        #   not the numerator.
        w = x^2*(x - 1)*t
        M = matrix(kx, 2, 2, vcat(coordinates(one(L), Ofin), coordinates(w, Ofin)))
        O = Hecke.GenOrd(Ofin, M, one(kx))
        @assert !is_equation_order(O)

        # O is non-maximal at p, so p IS an index divisor.
        for p in (Rfin(x - 1), Rfin(x))
          @test is_index_divisor(O, p)
          pd = @inferred prime_decomposition(O, p)
          @test !isempty(pd)
          for (P, _) in pd
            @test is_prime(P)
            @test O(p) in P
          end
        end
      end
    end

    @testset "over F_7(x) with 1/x not index divisor: split" begin
      kx, x = rational_function_field(GF(7), :x; cached = false)
      ky, y = polynomial_ring(kx, :y; cached = false)
      L, t = function_field(y^2 - (x + 1)//x; cached = false)

      Oinf = infinite_maximal_order(L)
      p = base_ring(Oinf)(1//x)

      @test Hecke._is_defining_polynomial_nice_at(Oinf, p)
      @test !is_index_divisor(Oinf, p)

      pd = @inferred prime_decomposition(Oinf, p)
      @test prod(P^e for (P, e) in pd) == ideal(Oinf, p)

      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        check_prime_2elem(P, 1, 1)
      end

      Ofin = finite_maximal_order(L)
      p = base_ring(Ofin)(x)
      @test !Hecke._is_defining_polynomial_nice_at(Ofin, p)
      @test is_index_divisor(Ofin, p)
      check_prime_2elem_single_above(Ofin, x, 1, 2)
    end

    @testset "over F_7(x) with 1/x not index divisor: inert" begin
      kx, x = rational_function_field(GF(7), :x; cached = false)
      ky, y = polynomial_ring(kx, :y; cached = false)
      L, t = function_field(y^2 - (3*x + 1)//x; cached = false)

      Oinf = infinite_maximal_order(L)
      p = base_ring(Oinf)(1//x)

      @test Hecke._is_defining_polynomial_nice_at(Oinf, p)
      @test !is_index_divisor(Oinf, p)

      pd = @inferred prime_decomposition(Oinf, p)
      @test prod(P^e for (P, e) in pd) == ideal(Oinf, p)
      check_prime_2elem_single_above(Oinf, p, 2, 1)

      Ofin = finite_maximal_order(L)
      p = base_ring(Ofin)(x)
      @test !Hecke._is_defining_polynomial_nice_at(Ofin, p)
      @test is_index_divisor(Ofin, p)
      check_prime_2elem_single_above(Ofin, x, 1, 2)
    end

    @testset "over F_7(x) with 1/x not index divisor: ramified" begin
      kx, x = rational_function_field(GF(7), :x; cached = false)
      ky, y = polynomial_ring(kx, :y; cached = false)
      L, t = function_field(y^2 - 1//x; cached = false)

      Oinf = infinite_maximal_order(L)
      p = base_ring(Oinf)(1//x)

      @test Hecke._is_defining_polynomial_nice_at(Oinf, p)
      @test !is_index_divisor(Oinf, p)

      pd = @inferred prime_decomposition(Oinf, p)
      @test prod(P^e for (P, e) in pd) == ideal(Oinf, p)
      check_prime_2elem_single_above(Oinf, p, 1, 2)

      Ofin = finite_maximal_order(L)
      p = base_ring(Ofin)(x)
      @test !Hecke._is_defining_polynomial_nice_at(Ofin, p)
      @test is_index_divisor(Ofin, p)
      check_prime_2elem_single_above(Ofin, x, 1, 2)
    end

    @testset "over number with non-integral defining polynomial" begin
      x = gen(Hecke.Globals.Qx)
      K, a = number_field(x^2 - 1//2, :a)
      O = Hecke.maximal_order(Hecke.GenOrd(ZZ, K))
      check_prime_2elem_single_above(O, 3, 2, 1)
      check_prime_2elem_single_above(O, 5, 2, 1)

      pd = @inferred prime_decomposition(O, ZZ(2))
      check_prime_2elem_single_above(O, 2, 1, 2)

      pd = @inferred prime_decomposition(O, ZZ(7))
      @test length(pd) == 2
      for (P, e) in pd
        @test e == 1
        check_prime_2elem(P, 1, 1)
      end
    end

    @testset "common index divisor (Dedekind's cubic)" begin
      # x^3 - x^2 - 2x - 8: the generator is nice, yet 2 divides the index of
      #   every element (essential index divisor) and splits P1*P2*P3
      x = gen(Hecke.Globals.Qx)
      K, a = number_field(x^3 - x^2 - 2*x - 8, :a)
      O = Hecke.maximal_order(Hecke.GenOrd(ZZ, K))
      @test is_index_divisor(O, ZZ(2))

      pd = @inferred prime_decomposition(O, ZZ(2))
      @test length(pd) == 3
      for (P, e) in pd
        check_prime_2elem(P, 1, 1)
      end
      @test prod(P^e for (P, e) in pd) == ideal(O, ZZ(2))
    end

    @testset "degree limits" begin
      # Check that prime_decomposition with limits is equivalent to
      #   filtering the full decomposition
      function check_prime_decomposition_with_limits(O, p, degree_limit, lower_limit)
        expected = [(P, e) for (P, e) in prime_decomposition(O, p)
                    if lower_limit <= inertia_degree(P) <= degree_limit]

        pd = @inferred prime_decomposition(O, p, degree_limit, lower_limit)
        @test eltype(pd) == Tuple{ideal_type(O), Int}
        @test length(pd) == length(expected)
        for (P, e) in pd
          @test (P, e) in expected
          @test Hecke.has_2_elem_normal(P)
          # gen_two must be a uniformizer at P, not at another prime above p
          @test ideal(O, P.gen_one, P.gen_two) == P
          @test 1 == valuation(ideal(O, P.gen_two), P)
        end
        return pd
      end

      # assumes that p = P1 * P2 with f(P1) = 1 and f(P2) = 2
      function check_prime_split_1_2(O, p)
        @test length(check_prime_decomposition_with_limits(O, p, 3, 0)) == 2

        P, _ = only(check_prime_decomposition_with_limits(O, p, 1, 0))
        @test inertia_degree(P) == 1

        P, _ = only(check_prime_decomposition_with_limits(O, p, 3, 2))
        @test inertia_degree(P) == 2

        @test isempty(check_prime_decomposition_with_limits(O, p, 3, 3))
      end

      # assumes that p is inert
      function check_prime_inert(O, p)
        n = degree(O)
        @test isempty(check_prime_decomposition_with_limits(O, p, n - 1, 0))

        P, e = only(check_prime_decomposition_with_limits(O, p, n, n))
        @test e == 1
        @test Hecke.has_princ_gen(P)
      end

      @testset "Kummer-Dedekind" begin
        kx, x = rational_function_field(GF(2), :x; cached = false)
        ky, y = polynomial_ring(kx, :y; cached = false)
        # modulo x: y^3 - x - 1 = (y + 1)(y^2 + y + 1)
        L, _ = function_field(y^3 - x - 1; cached = false)
        O = finite_maximal_order(L)

        p = O.R(x)
        check_prime_split_1_2(O, p)

        p = O.R(x^2 + x + 1)
        check_prime_inert(O, p)
      end

      @testset "general: finite order" begin
        kx, x = rational_function_field(GF(2), :x; cached = false)
        ky, y = polynomial_ring(kx, :y; cached = false)
        L, _ = function_field(y^3 - (x + 1)//x^3; cached = false)
        O = finite_maximal_order(L)

        p = O.R(x)
        check_prime_split_1_2(O, p)
      end

      @testset "general: infinite order" begin
        kx, x = rational_function_field(GF(2), :x; cached = false)
        ky, y = polynomial_ring(kx, :y; cached = false)
        L, _ = function_field(y^3 - x^3 - 1; cached = false)
        O = infinite_maximal_order(L)

        p = O.R(1//x)
        check_prime_split_1_2(O, p)
      end

      @testset "general: inert" begin
        kx, x = rational_function_field(GF(5), :x; cached = false)
        ky, y = polynomial_ring(kx, :y; cached = false)
        L, _ = function_field(y^2 - (x + 2)//x^2; cached = false)
        O = finite_maximal_order(L)

        p = O.R(x)
        check_prime_inert(O, p)
      end

      @testset "general: single ramified prime" begin
        kx, x = rational_function_field(GF(5), :x; cached = false)
        ky, y = polynomial_ring(kx, :y; cached = false)
        L, _ = function_field(y^2 - (x + 1)//x; cached = false)
        O = finite_maximal_order(L)

        p = O.R(x)
        P, e = only(check_prime_decomposition_with_limits(O, p, 2, 0))
        @test (inertia_degree(P), e) == (1, 2)
        @test isempty(check_prime_decomposition_with_limits(O, p, 2, 2))
      end

      @testset "general: number field" begin
        x = gen(Hecke.Globals.Qx)
        K, _ = number_field(x^3 - 3//8, :a)
        O = Hecke.maximal_order(Hecke.GenOrd(ZZ, K))

        p = ZZ(2)
        check_prime_split_1_2(O, p)
      end
    end
  end
end

@testset "Ideals for orders over function fields" begin
  k = GF(7)
  kx, x = rational_function_field(k, "x")
  kt = parent(numerator(x))
  ky, y = polynomial_ring(kx, "y")
  F, a = function_field(y^2+x)
  O = integral_closure(kt, F)

  h = O.R(x^2+1)

  f1 = y+5*x+2
  f2 = y+2*x+5

  I = ideal(O, h, O(y+5*x+2))
  J = ideal(O, h, O(y+2*x+5))
  K2 = ideal(O, h)
  @test K2 == I*J

  A = I^3*J
  L = @inferred factor(A)
  G = [(fac,e) for (fac,e) in L]
  @test (I,3) in G
  @test (J,1) in G
  @test length(G)==2

  k = QQ
  kx, x = rational_function_field(k, "x")
  kt = parent(numerator(x))
  ky, y = polynomial_ring(kx, "y")
  F, a = function_field(y^2+x*y+x^3+y^3)
  O = integral_closure(kt, F)

  @test (@inferred index(O)) == x^2 - 1//3*x
  h = O.R(x)
  L = prime_decomposition(O, h)
  @test prod([f[1]^f[2] for f in L]) == ideal(O, h)

  for (P, _) in L
    F, OtoF = residue_field(O, P)
    @test (@inferred kernel(OtoF)) === P
    for i in 1:10
      a = dot([rand(base_ring(O), 1:5, 1:5) for i in 1:degree(O)], basis(O))
      b = dot([rand(base_ring(O), 1:5, 1:5) for i in 1:degree(O)], basis(O))
      @test OtoF(a) * OtoF(b) == OtoF(a * b)
      c = OtoF(a)
      @test OtoF(OtoF\c) == c
    end
  end

  k = GF(5)
  kt, t = rational_function_field(k, "t")
  ktx, x = kt["x"]
  F, a = function_field(x^5+x+3*t+1)
  OF = Hecke.finite_maximal_order(F)
  OI = Hecke.infinite_maximal_order(F)
  lp = prime_decomposition(OF, numerator(t-1))
  for (P, _) in lp
    K, OFtoK = residue_field(OF, P)
    @test (@inferred kernel(OFtoK)) === P
    for i in 1:10
      a = dot([rand(base_ring(OF), 1:5) for i in 1:degree(OF)], basis(OF))
      b = dot([rand(base_ring(OF), 1:5) for i in 1:degree(OF)], basis(OF))
      @test OFtoK(a) * OFtoK(b) == OFtoK(a * b)
      c = rand(K)
      @test OFtoK(OFtoK\c) == c
    end
  end
  lp = prime_decomposition(OI, base_ring(OI)(1//t))
  for (P, _) in lp
    K, OItoK = residue_field(OI, P)
    @test (@inferred kernel(OItoK)) === P
    for i in 1:10
      a = OI(numerator(rand(kt, 1:5))(1//t))
      b = OI(numerator(rand(kt, 1:5))(1//t))
      @test OItoK(a) * OItoK(b) == OItoK(a * b)
      c = rand(K)
      @test OItoK(OItoK\c) == c
    end
  end
end

let
  # hashing of fractional ideals
  k = GF(7)
  kx, x = rational_function_field(k, "x")
  kt = parent(numerator(x))
  ky, y = polynomial_ring(kx, "y")
  F, a = function_field(y^2+x)
  O = integral_closure(kt, F)
  @test hash(a*O) == hash(a*O)

  @test a * O + a * O == a * O
end

let # 2266
  K = algebraic_closure(QQ)
  Kx, x = rational_function_field(K,"x")
  KxY, Y = polynomial_ring(Kx, "Y")
  P = Y^2 - x^3 - x^2
  kC, y = function_field(P, "y")
  OC = finite_maximal_order(kC)
  I = ideal(OC(x),OC(y))
  lp = factor(I)
  @test all(is_prime(p) for (p,_) in lp)
  @test prod(p^e for (p, e) in lp) == I
end

@testset "Fractional ideal factorization with cancelling norms" begin
  # The two primes above x cancel in the norm of their quotient.
  K, x = rational_function_field(algebraic_closure(QQ), :x; cached = false)
  _, Y = polynomial_ring(K, :Y; cached = false)
  F, y = function_field(Y^2 - x^3 - 1, :y; cached = false)
  O = finite_maximal_order(F)
  p = ideal(O, F(x), y - 1)
  q = ideal(O, F(x), y + 1)
  A = fractional_ideal(p) * inv(fractional_ideal(q))

  @test isone(norm(A))
  @test factor(A) == Dict(p => 1, q => -1)
end

@testset "Scaling ideals in function field by base-field elements" begin
  kx, x = rational_function_field(GF(5), :x; cached = false)
  ky, y = polynomial_ring(kx, :y; cached = false)
  F, a = function_field(y^2 - x^3 - x - 1; cached = false)

  function check_scaling(I, c)
    O = order(I)
    cI = @inferred c*I
    @test order(cI) === O
    @test cI == I*c
    @test inv(c)*cI == I
    @test cI == @inferred (F(c)*O)*I
    @test cI == fractional_ideal(O, c*basis_matrix(I))
  end

  Ofin = finite_maximal_order(F)
  Oinf = infinite_maximal_order(F)

  for (O, c) in ((Ofin, x), (Ofin, x^2+1), (Ofin, x//(x + 1)),
                 (Oinf, 1//x), (Oinf, 1//(x^2+1)), (Oinf, (x + 1)//x))
    # a*O is GenOrdFracIdl
    check_scaling(a*O, c)
  end

  # A vector can generate a fractional ideal at finite places or at infinity.
  u, v = a/F(x), inv(F(x + 1))
  for O in (Ofin, Oinf)
    @test fractional_ideal(O, [u, v, zero(F)]) == u*O + v*O
    @test iszero(fractional_ideal(O, elem_type(F)[]))
    @test_throws ArgumentError fractional_ideal(O, [zero(kx)])
  end

  # check multiplication of "integral" ideal by the scalar in the base field
  I0 = ideal(Ofin, Ofin(x^2 + 1))
  @test @inferred(x*I0) isa Hecke.GenOrdFracIdl
  @test @inferred((x//(x + 1))*I0) isa Hecke.GenOrdFracIdl
  @test @inferred(x*I0) == @inferred(x*fractional_ideal(I0))

  # check multiplication of "integral" ideal by the scalar in the coordinate ring
  c = numerator(x)
  @test @inferred(c*I0) isa Hecke.GenOrdIdl
  @test @inferred(c*I0) == ideal(Ofin, c*basis_matrix(I0; copy = false))
  @test @inferred(c*I0) == @inferred(Ofin(x^3 + x)*Ofin)

  # check multiplication of "integral" ideal by the order element
  c = Ofin(x)
  @test @inferred(c*I0) isa Hecke.GenOrdIdl
  @test @inferred(c*I0) == ideal(Ofin, numerator(x)*basis_matrix(I0; copy = false))
  @test @inferred(c*I0) == @inferred(Ofin(x^3 + x)*Ofin)

  # x has a pole at infinity so we cannot construct (x)_inf directly
  #   yet scaling must work
  I = @inferred a*Oinf
  @test_throws ErrorException Oinf(x)
  @test_throws ErrorException ideal(Oinf, x) * I
  check_scaling(I, x)

  # check that principal ideals multiplication cancels terms (and stays principal)
  A = fractional_ideal(ideal(Ofin, Ofin(a)), numerator(x))
  B = fractional_ideal(ideal(Ofin, Ofin(x)), numerator(x + 1))
  C = @inferred(A*B)

  @test denominator(C; copy = false) == Ofin.R(x + 1)
  @test isdefined(C, :num)
  @test Hecke.has_princ_gen(numerator(C; copy = false))
end

@testset "Equality in non-maximal order" begin
  x = gen(Hecke.Globals.Qx)
  K, a = number_field(x^2 - 5, :a)
  O = Hecke.GenOrd(ZZ, K) # non-maximal of conductor 2

  I = ideal(O, 2, O(1 + a)) # prime above 2
  A = fractional_ideal(I)
  @test I*inv(I) == A # I is non-invertible!
  @test A == A
  @test A == deepcopy(A)

  O2 = Hecke.GenOrd(ZZ, K)
  @test ideal(O, 2) != ideal(O2, 2)
  @test fractional_ideal(ideal(O, 2)) != fractional_ideal(ideal(O2, 2))
end

@testset "0/1 ideals" begin
  kx, x = rational_function_field(QQ, :x; cached = false)
  ky, y = polynomial_ring(kx, :y; cached = false)
  F, a = function_field(y^2 - x^3 - x - 1; cached = false)
  Ofin = finite_maximal_order(F)
  Oinf = infinite_maximal_order(F)

  for O in (Ofin, Oinf)
    Z = ideal(O, zero(O))
    U = ideal(O, one(O))

    @test is_zero(Z)
    @test !is_one(Z)
    @test is_zero(norm(Z)) && is_zero(minimum(Z))
    @test Z == ideal(O, 0)

    @test is_one(U)
    @test !is_zero(U)
    @test is_one(norm(U)) && is_one(minimum(U))
    @test U == ideal(O, 1)

    # The smallest Int exponent must work for integral and fractional ideals.
    Ufrac = fractional_ideal(U)
    @test U^typemin(Int) == Ufrac
    @test Ufrac^typemin(Int) == Ufrac

    @test Z == Z + Z
    @test is_zero(Z + Z)

    @test Z == Z * Z
    @test is_zero(Z * Z)

    @test Z == Z * U
    @test is_zero(Z * U)

    @test U == U + U
    @test is_one(U + U)

    @test U == U * U
    @test is_one(U * U)

    @test U == U + Z
    @test is_one(U + Z)
  end
end

@testset "Reduction modulo ideal" begin
  # x and x shifted by a random combination of the ideal's basis vectors must
  # reduce to the same representative: this is what distinguishes a
  # canonical reduction from merely finding *some* congruent representative
  function test_mod_common(O, I, rand_range; ntests::Int = 10)
    @test iszero(mod(zero(O), I))

    b = basis(I)
    for _ in 1:ntests
      x = O([rand(base_ring(O), rand_range) for _ in 1:degree(O)])
      m = mod(x, I)
      @test x - m in I
      @test mod(m, I) == m # already reduced elements are fixed points

      shift = sum(rand(base_ring(O), rand_range)*b[i] for i in 1:length(b))
      @test mod(x + shift, I) == m
    end
  end

  @testset "over F_3(t): unit ideal" begin
    k, t = rational_function_field(GF(3), :t; cached = false)
    K, a = function_field(polynomial(k, [t, 0, 1]); cached = false)
    OK = finite_maximal_order(K)

    I = OK(2)*OK
    @test isone(I)
    test_mod_common(OK, I, 0:3)

    # everything is zero modulo the unit ideal
    for _ in 1:5
      x = OK([rand(base_ring(OK), 0:3) for _ in 1:degree(OK)])
      @test iszero(mod(x, I))
    end
  end

  @testset "over F_3(t): ideal with non-diagonal HNF" begin
    k, t = rational_function_field(GF(3), :t; cached = false)
    K, a = function_field(polynomial(k, [t, 0, 1]); cached = false)
    OK = finite_maximal_order(K)
    kt = base_ring(OK)
    tt = gen(kt)

    # a prime above t+1 (it splits since -t is a square mod t+1);
    # its lower-left HNF basis matrix has a nonzero off-diagonal entry, so
    # that the reduction order (ascending vs descending) actually matters
    I = prime_decomposition(OK, tt + 1)[1][1]
    @test !iszero(Hecke.basis_matrix(I)[2, 1])

    test_mod_common(OK, I, 0:5)

    # regression test: reducing in ascending coordinate order (instead of
    # descending) does not give a canonical representative
    b = basis(I)
    x = OK([tt^3 + tt + 2, tt^2 + 1])
    y = x + b[1] - tt*b[2]
    @test mod(x, I) == mod(y, I)
  end
end

@testset "residue_field with different base field types (finite)" begin
  for k in [Native.GF(5), Native.GF(ZZ(5))]
    kx, x = rational_function_field(k, :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    F, _ = function_field(y^2 - x^3 - x - 1; cached = false)
    Ofin = finite_maximal_order(F)
    Oinf = infinite_maximal_order(F)
    lp = [prime_decomposition(Ofin, numerator(x));
          prime_decomposition(Ofin, numerator(x)^2 + 2);
          prime_decomposition(Oinf, base_ring(Oinf)(1//x))]
    for (P, _) in lp
      O = order(P)
      K, OtoK = residue_field(O, P)
      @test K isa FqField
      @test (@inferred kernel(OtoK)) === P

      for c in (zero(K), one(K), gen(K), gen(K)^2 + 2)
        @test OtoK(preimage(OtoK, c)) == c
      end

      for b in basis(P)
        @test iszero(OtoK(b))
      end
    end
  end
end

@testset "Generic order uniformizers and coprime lifts" begin
  function test_uniformizer_and_coprime_lifts(O, p, q)
    K = Hecke.field(O)
    u = @inferred uniformizer(p)
    @test parent(u) === O
    @test u in p
    @test !(u in p^2)
    @test valuation(ideal(O, u), p) == 1
    @test uniformizer(p) === u
    @test uniformizer(deepcopy(p)) == u
    @test Hecke.has_2_elem_normal(p)
    @test valuation(ideal(O, Hecke._gen_two(p)), p) == 1

    function test_p_uniformizer_and_anti_uniformizer(P)
      v = @inferred Hecke.p_uniformizer(P)
      @test parent(v) === O
      @test valuation(ideal(O, v), p) == 1
      @test Hecke.p_uniformizer(P) === v
      @test Hecke.p_uniformizer(deepcopy(P)) == v
      a = @inferred anti_uniformizer(P)
      @test parent(a) === K
      @test a in inv(fractional_ideal(p))
      @test valuation(a*O, p) == -1
      @test anti_uniformizer(P) === a
      @test anti_uniformizer(deepcopy(P)) == a
      for (Q, _) in prime_decomposition(O, minimum(p))
        @test valuation(ideal(O, v), Q) == (Q == p ? 1 : 0)
        @test valuation(a*O, Q) == (Q == p ? -1 : 0)
      end
    end
    test_p_uniformizer_and_anti_uniformizer(p)

    # An ideal reconstructed from its matrix has no stored two-generator
    # presentation. Finding a uniformizer must also work in this case.
    P = ideal(O, basis_matrix(p); M_in_hnf = true)
    @test !Hecke.has_2_elem(P)
    v = uniformizer(P)
    @test v in p && !(v in p^2)
    @test uniformizer(P) === v
    test_p_uniformizer_and_anti_uniformizer(P)

    if ramification_index(p) == 1
      # This is still the same prime, but the supplied second generator has
      # valuation two and must not be used as a uniformizer.
      P = ideal(O, minimum(p), u*u)
      @test P == p
      @test !Hecke.has_2_elem_normal(P)
      v = uniformizer(P)
      @test v in p && !(v in p^2)
      @test uniformizer(P) === v
      test_p_uniformizer_and_anti_uniformizer(P)
    end

    I = fractional_ideal(p)
    for J in (fractional_ideal(ideal(O, one(O))), I, inv(I), inv(K(q))*I)
      e = valuation(J, p)
      scale = e < 0 ? inv(K(u))^(-e) : K(u)^e
      normalized = inv(scale)*J
      c = Hecke.coprime_to(normalized, p)
      @test parent(c) === K
      @test c in normalized
      @test valuation(c*O, p) == 0
    end
    @test_throws ArgumentError Hecke.coprime_to(I, p)
    @test_throws ArgumentError uniformizer(ideal(O, zero(O)))
    @test_throws ArgumentError uniformizer(ideal(O, one(O)))
    @test_throws ArgumentError uniformizer(p^2)
    @test_throws ArgumentError Hecke.p_uniformizer(ideal(O, zero(O)))
    @test_throws ArgumentError Hecke.p_uniformizer(ideal(O, one(O)))
    @test_throws ArgumentError Hecke.p_uniformizer(p^2)
    @test_throws ArgumentError anti_uniformizer(ideal(O, zero(O)))
    @test_throws ArgumentError anti_uniformizer(ideal(O, one(O)))
    @test_throws ArgumentError anti_uniformizer(p^2)
  end

  K, a = quadratic_field(-5)
  O = maximal_order(Hecke.GenOrd(ZZ, K))
  for q in (2, 3, 11), (p, _) in prime_decomposition(O, ZZ(q))
    test_uniformizer_and_coprime_lifts(O, p, K(q))
  end

  for k in (GF(5), QQ)
    kt, t = rational_function_field(k, :t; cached = false)
    K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
    O = finite_maximal_order(K)
    for q in (t, t - 1, t^3 + t + 1), (p, _) in prime_decomposition(O, base_ring(O)(q))
      test_uniformizer_and_coprime_lifts(O, p, K(q))
    end
    Oinf = infinite_maximal_order(K)
    for (p, _) in prime_decomposition(Oinf, base_ring(Oinf)(inv(t)))
      test_uniformizer_and_coprime_lifts(Oinf, p, inv(K(t)))
    end

    K, a = function_field(polynomial(kt, [-t^2 - 1, 0, 1]); cached = false)
    Oinf = infinite_maximal_order(K)
    for (p, _) in prime_decomposition(Oinf, base_ring(Oinf)(inv(t)))
      test_uniformizer_and_coprime_lifts(Oinf, p, inv(K(t)))
    end
  end
end

@testset "Extending generic order residue field maps" begin
  function test_extended_residue_map(O, p, b, q)
    K = Hecke.field(O)
    F, rho = residue_field(O, p)
    f = extend(rho, K)
    @test domain(f) === K
    @test codomain(f) === F
    @test_throws ArgumentError extend(rho, QQ)
    @test_throws ArgumentError f(zero(O))
    @test_throws ArgumentError preimage(f, zero(O))

    for c in basis(O)
      @test f(K(c)) == rho(c)
      @test f(K(c)/(1 + q)) == rho(c)
    end
    for y in (zero(F), one(F), rho(O(b)))
      x = preimage(f, y)
      @test parent(x) === K
      @test f(x) == y
    end

    # At the chosen split prime, b specializes to eps = +/-1.
    # The fraction 1/(b + eps) is locally integral, but its scalar denominator
    # vanishes at p because b + eps vanishes at the other split prime.
    eps = iszero(rho(O(b - 1))) ? one(K) : -one(K)
    x = inv(b + eps)
    _, d = Hecke.integral_split(x, O)
    @test iszero(rho(O(d)))
    y = inv(rho(O(b + eps)))
    @test f(x) == y
    @test f(x + 1) == y + 1
    @test f(x*x) == y*y
    @test_throws ArgumentError f(inv(b - eps))
    @test_throws ArgumentError f(inv(K(q)))
  end

  K, a = quadratic_field(-5)
  O = maximal_order(Hecke.GenOrd(ZZ, K))
  p = first(prime_decomposition(O, ZZ(3)))[1]
  test_extended_residue_map(O, p, a, K(3))

  for k in (GF(5), QQ)
    kt, t = rational_function_field(k, :t; cached = false)
    K, a = function_field(polynomial(kt, [-t^2 - 1, 0, 1]); cached = false)
    O = finite_maximal_order(K)
    p = first(prime_decomposition(O, base_ring(O)(t)))[1]
    test_extended_residue_map(O, p, a, K(t))

    Oinf = infinite_maximal_order(K)
    p = first(prime_decomposition(Oinf, base_ring(Oinf)(inv(t))))[1]
    test_extended_residue_map(Oinf, p, a/K(t), inv(K(t)))
  end
end
