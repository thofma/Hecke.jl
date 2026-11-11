# Local freeness and principality respect sides, ranks, and coefficient ideals.
@testset "Rank-one local freeness" begin
  function test_principal_generator(I, p, side)
    fl, x = is_locally_principal_with_data(I, p; side)
    @test fl
    @test parent(x) === algebra(base_ring(I))
    @test x in I
    @test is_equal_locally(I, ideal(base_ring(I), x; side), p)
  end

  function test_local_generator(O, L, p, side)
    @test is_locally_free(L, p; side)
    fl, x = is_locally_free_with_data(L, p; side)
    @test fl
    @test parent(x) === algebra(O)
    @test x in L
    C = AlgebraOrders.underlying_lattice(O)
    generated = side === :left ? C*x : x*C
    @test Hecke.is_equal_locally(Hecke.coefficient_lattice(L), generated, p)
    if L isa Hecke.AssociativeAlgebraOrderIdeal
      @test is_locally_principal(L, p; side)
    end
    y = locally_free_basis(L, p; side)
    @test y in L
    generated = side === :left ? C*y : y*C
    @test Hecke.is_equal_locally(Hecke.coefficient_lattice(L), generated, p)
  end

  for (R, K, pi) in algebra_order_test_rings()
    p = R(pi)
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    O = AlgebraOrders.order(A, R, [e11, e12, e21, e22])
    a = pi*e11 + e22
    for side in (:left, :right)
      I = ideal(O, a; side)
      test_local_generator(O, I, p, side)
      test_principal_generator(I, p, side)
      L = inv(pi)*AlgebraOrders.underlying_lattice(I)
      test_local_generator(O, L, p, side)
      @test is_locally_free(O, Hecke.coefficient_lattice(L), p; side)
      @test !Hecke.is_full_lattice(ideal(O, e11; side))
      @test_throws ArgumentError is_locally_free(ideal(O, e11; side), p; side)
      @test_throws ArgumentError is_locally_free_with_data(
        ideal(O, e11; side), p; side)
      @test is_locally_principal(ideal(O, e11; side), p; side)
      @test is_locally_principal(ideal(O, zero(O); side), p; side)
      test_principal_generator(ideal(O, e11; side), p, side)
      test_principal_generator(ideal(O, zero(O); side), p, side)
    end
    I = right_ideal(O, a)
    @test_throws ArgumentError is_locally_free(I, p; side = :twosided)
    @test_throws ArgumentError is_locally_free(I, zero(R))
    @test_throws ArgumentError is_locally_free(I, one(R))
    @test_throws ArgumentError is_locally_free(I, p^2)
    @test_throws ArgumentError is_locally_principal(I, p; side = :twosided)
    @test_throws ArgumentError is_locally_principal(I, p; side = :left)
    for badp in (zero(R), one(R), p^2)
      @test_throws ArgumentError is_locally_principal(I, badp)
      @test_throws ArgumentError is_locally_principal(
        ideal(O, zero(O); side = :right), badp)
    end
    O2 = AlgebraOrders.order(AlgebraOrders.underlying_lattice(O))
    @test_throws ArgumentError is_locally_free(O2, I, p)
    @test_throws ArgumentError is_locally_free_with_data(O2, I, p)
    @test_throws ArgumentError is_locally_free(O2,
      AlgebraOrders.underlying_lattice(I), p)

    E = AlgebraOrders.order(A, R, [e11, e12, pi*e21, e22])
    for side in (:left, :right)
      L = lattice(A, E, AlgebraOrders.underlying_lattice(O); side)
      @test !is_locally_free(L, p; side)
      fl, x = is_locally_free_with_data(L, p; side)
      @test !fl && iszero(x)
      @test parent(x) === A
      @test_throws ArgumentError locally_free_basis(L, p; side)
      @test !is_locally_principal(ideal(E, pi*L; side), p; side)
      test_local_generator(E, ideal(E, pi*one(A); side), p, side)
    end

    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    I0 = twosided_ideal(Z, zero(Z))
    @test is_locally_free(I0, p)
    @test is_locally_free_with_data(I0, p) == (true, zero(algebra(Z)))
    @test iszero(locally_free_basis(I0, p))
    @test is_locally_principal(I0, p)
    @test_throws ArgumentError is_locally_free(I0, one(R))
  end

  for (R, K, C, pi) in algebra_order_dedekind_test_rings()
    p = first(factor(ideal(R, R(pi))))[1]
    A = matrix_algebra(K, 2)
    O = AlgebraOrders.order(A, R, basis(A))
    L = lattice(A, R, pseudo_matrix(R, identity_matrix(K, 4), fill(C, 4)))
    for side in (:left, :right)
      I = lattice(A, O, L; side)
      test_local_generator(O, I, p, side)
      test_local_generator(O, inv(pi)*I, p, side)
      test_local_generator(O, ideal(O, pi*one(A); side), p, side)
      e = A(K[1 0; 0 0])
      J = ideal(O, side === :right ? e*L : L*e; side)
      @test !Hecke.is_full_lattice(J)
      @test is_locally_principal(J, p; side)
      test_principal_generator(J, p, side)
    end
  end

  A = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  E = AlgebraOrders.order(A, ZZ,
    [A(QQ[1 0; 0 0]), A(QQ[0 1; 0 0]),
     A(QQ[0 0; 2 0]), A(QQ[0 0; 0 1])])
  for side in (:left, :right)
    L = lattice(A, E, AlgebraOrders.underlying_lattice(O); side)
    test_local_generator(E, L, ZZ(3), side)
    I = ideal(E, 2*L; side)
    @test !is_locally_principal(I, ZZ(2); side)
    @test is_locally_principal(I, ZZ(3); side)
  end

  A = Hecke.StructureConstantAlgebra(polynomial(QQ, [1, 1, 1]))
  O = AlgebraOrders.order(A, ZZ, basis(A))
  for p in (ZZ(2), ZZ(3)), side in (:left, :right)
    test_local_generator(O, ideal(O, 2*one(A) + A[2]; side), p, side)
  end

  K, t = rational_function_field(QQ, "t")
  R = parent(numerator(t))
  p = R(t)
  for A in (matrix_algebra(K, 2), quaternion_algebra(K, -1, -1))
    O = AlgebraOrders.order(A, R, basis(A))
    for side in (:left, :right)
      L = lattice(A, O, AlgebraOrders.underlying_lattice(O); side)
      test_local_generator(O, L, p, side)
      test_local_generator(O, inv(t)*L, p, side)
    end
  end
  A = matrix_algebra(K, 2)
  O = AlgebraOrders.order(A, R, basis(A))
  E = AlgebraOrders.order(A, R,
    [A(K[1 0; 0 0]), A(K[0 1; 0 0]),
     A(K[0 0; t 0]), A(K[0 0; 0 1])])
  for side in (:left, :right)
    test_principal_generator(ideal(O, A(K[1 0; 0 0]); side), p, side)
    L = lattice(A, E, AlgebraOrders.underlying_lattice(O); side)
    @test !is_locally_free(L, p; side)
    fl, x = is_locally_free_with_data(L, p; side)
    @test !fl && iszero(x)
    @test_throws ArgumentError locally_free_basis(L, p; side)
  end

  k, u = rational_function_field(GF(2), "u")
  K, t = rational_function_field(k, "t")
  R = localization(K, degree)
  A = matrix_algebra(K, 1)
  O = AlgebraOrders.order(A, R, basis(A))
  for side in (:left, :right)
    L = lattice(A, O, AlgebraOrders.underlying_lattice(O); side)
    test_local_generator(O, t*L, R(inv(t)), side)
  end
end

@testset "Nonprincipal ideals of smaller rank" begin
  for (R, K, pi) in algebra_order_test_rings()
    x, y = zero_matrix(K, 3, 3), zero_matrix(K, 3, 3)
    x[1, 2], y[1, 3] = one(K), one(K)
    A = matrix_algebra(K, [identity_matrix(K, 3), x, y]; isbasis = true)
    O = AlgebraOrders.order(A, R, basis(A))
    for side in (:left, :right)
      I = ideal(O, [A(x), A(y)]; side)
      @test Hecke.rank(I) == 2 < dim(A)
      @test !is_locally_principal(I, R(pi); side)
      @test is_locally_principal_with_data(I, R(pi); side) == (false, zero(A))
      @test is_locally_principal(ideal(O, A(x); side), R(pi); side)
    end
  end
end
