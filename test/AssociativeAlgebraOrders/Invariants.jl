@testset "Order invariants" begin
  for (R, K, _) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    O = AlgebraOrders.order(A, R, basis(A))
    a = A(K[1 2; 0 3])
    x = O(a)
    for f in (tr, trred, norm, normred)
      @test f(x) == R(f(a))
      @test parent(f(x)) === R
    end
    for f in (charpoly, minpoly, Hecke.reduced_charpoly)
      g = f(x)
      @test base_ring(parent(g)) === R
      @test collect(coefficients(change_base_ring(K, g))) == collect(coefficients(f(a)))
      S, = polynomial_ring(R, "z")
      @test parent(f(S, x)) === S
      @test f(S, x) == change_base_ring(R, f(a); parent = S)
      T, = polynomial_ring(K, "z")
      @test parent(f(T, x)) === T
      @test collect(coefficients(f(T, x))) == collect(coefficients(f(a)))
    end

    B = basis_matrix(O)
    for side in (:left, :right)
      C = representation_matrix(x, side)
      @test base_ring(C) === R
      @test change_base_ring(K, C)*B == B*representation_matrix(a, side)
    end
    @test_throws ArgumentError representation_matrix(x, :invalid)
    @test Hecke.trace_matrix(O) == change_base_ring(base_ring(Hecke.trace_matrix(O)), Hecke.trace_matrix(A))
    @test Hecke.trred_matrix(O) == change_base_ring(base_ring(Hecke.trred_matrix(O)), Hecke.trred_matrix(basis(A)))
    @test (@inferred Hecke.trred_matrix(O)) == Hecke.trred_matrix(O)
    @test (@inferred discriminant(O)) == discriminant(O)
    T = Hecke.trred_matrix(O)
    T[1, 1] += one(base_ring(T))
    @test Hecke.trred_matrix(O)[1, 1] != T[1, 1]
    @test discriminant(O) == R(-1)
  end

  A = quaternion_algebra(QQ, -1, -1)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  OO = Hecke.order(A, basis(A); is_basis = true)
  @test Hecke.trred_matrix(O) == Hecke.trred_matrix(OO)
  @test discriminant(O) == discriminant(OO)
  x = O(basis(A)[2])
  @test normred(x) == ZZ(1)
  @test x*x == -one(O)
end

# Trace duals and denominators are computed in the coefficient lattice.
@testset "Trace duals and denominators" begin
  for (R, K, a) in (algebra_order_test_rings()...,
      ((R, K, a) for (R, K, _, a) in algebra_order_dedekind_test_rings())...)
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    O = AlgebraOrders.order(A, R, [e11, e12, a*e21, e22])
    D = Hecke.trace_dual(O)
    @test base_ring(D) === O && is_left_ideal(D) && is_right_ideal(D)
    @test Hecke.coefficient_lattice(D) == lattice(A, R, [e11, inv(a)*e12, e21, e22])
    @test Hecke.denominator_ideal(D, O) == ideal(R, R(a))
    @test Hecke.denominator_ideal(inv(a)*one(A), O) == ideal(R, R(a))
    @test isone(Hecke.denominator_ideal(zero(A), O))
  end

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = ideal(R, 2, R(1 + a))
  C = fractional_ideal(P)
  U = fractional_ideal(ideal(R, one(R)))
  A = matrix_algebra(K, 2)
  O = AlgebraOrders.order(lattice(A, R,
    pseudo_matrix(R, identity_matrix(K, 4), [U, C, inv(C), U])))
  @test !is_principal(P)
  @test Hecke.denominator_ideal(basis(A)[2], O) == P
  @test Hecke.coefficient_lattice(Hecke.trace_dual(O)) ==
        AlgebraOrders.underlying_lattice(O)
end


# Dedekind discriminants are ideals and include both pseudo-basis coefficients.
@testset "Dedekind order discriminants" begin
  for (R, K, C, p) in algebra_order_dedekind_test_rings()
    A = matrix_algebra(K, 2)
    U = fractional_ideal(ideal(R, one(R)))
    O = AlgebraOrders.order(lattice(A, R, pseudo_matrix(R,
          identity_matrix(K, 4), [U, C, p*inv(C), U])))
    @test (@inferred discriminant(O)) == ideal(R, R(p))^2
    @test order(discriminant(O)) === R
    S = AlgebraOrders.order(lattice(A, R, pseudo_matrix(R,
          identity_matrix(K, 4), [U, C, inv(C), U])))
    @test discriminant(S) == ideal(R, one(R))
    @test discriminant(O) == Hecke.module_index(O, S)^2*discriminant(S)
    if R isa Hecke.AbsNumFieldOrder
      @test discriminant(O) == discriminant(codomain(Hecke.to_old_world(O)))
    end
  end
end
