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

# Test sections and unit indices of definite quaternion orders.
@testset "Sections and unit indices of definite orders" begin
  # For one place see Wei and Yu, Lemma 2.4 (arXiv:1208.5612).
  # Here O is the skew polynomial ring over E = F_2[i] = F_4 with j^2 = x
  # and j*c = c^2*j for c in E. Degrees in j add, so O^* = E^* has order 3.
  # The suborder U meets E in F_2, giving index 1.
  F, x = rational_function_field(GF(2), :x)
  R = parent(numerator(x))
  A = quaternion_algebra(F, 1, x)
  O = AlgebraOrders.order(A, R, basis(A))
  dims = [AlgebraOrders._section_dimension(O, [i]) for i in -3:1]
  @test dims == [8, 6, 4, 2, 0]
  @test (@inferred AlgebraOrders._unit_group_modulo_scalars_order(O)) == 3
  _, i, j, ij = basis(A)
  U = AlgebraOrders.order(A, R, [one(A), x*i, x*j, x*ij])
  @test (@inferred AlgebraOrders._section_dimension(U, [0])) == 1
  @test AlgebraOrders._unit_group_modulo_scalars_order(U) == 1
  B = matrix_algebra(F, 2)
  M = AlgebraOrders.order(B, R, basis(B))
  @test_throws ArgumentError AlgebraOrders._section_dimension(M, [0])
  @test_throws ArgumentError AlgebraOrders._unit_group_modulo_scalars_order(M)

  # For x = z + 1/z we have R = F_5[z, 1/z]. Modulo R^*, the units of O
  # are represented by c and c*j for c in F_5[i]^* = F_25^*, giving
  # 2*(25-1)/(5-1) = 12 (Rungtanapirom, Stix and Vdovina, Proposition 2.1,
  # arXiv:1808.03290). The c*j span V(div(z)) over F_5. Since x is a
  # nonunit in R, U contains only the (25-1)/(5-1) = 6 constant classes.
  F, x = rational_function_field(GF(5), :x)
  K, z = function_field(polynomial(F, [1, -x, 1]))
  A = quaternion_algebra(K, 2, z)
  O = AlgebraOrders.order(A, finite_maximal_order(K), basis(A))
  T = infinite_maximal_order(K)
  m = [valuation(z*T, p) for p in Hecke._infinite_places(K)]
  @test_throws ArgumentError AlgebraOrders._section_dimension(O, [0])
  @test AlgebraOrders._section_dimension(O, [0, 1]) == 0
  @test (@inferred AlgebraOrders._section_dimension(O, 3*m)) == 2
  V = Hecke._riemann_roch_space(AlgebraOrders._section_matrices(O, m)...)
  @test last(rref(V)) == identity_matrix(F, 8)[[5, 7], :]
  @test (@inferred AlgebraOrders._unit_group_modulo_scalars_order(O)) == 12
  _, i, j, ij = basis(A)
  U = AlgebraOrders.order(A, base_ring(O), [one(A), i, K(x)*j, K(x)*ij])
  @test AlgebraOrders._unit_group_modulo_scalars_order(U) == 6

  K, a = function_field(polynomial(F, [-2, 0, 1]))
  A = matrix_algebra(K, 1)
  O = AlgebraOrders.order(A, finite_maximal_order(K), basis(A))
  @test AlgebraOrders._section_dimension(O, [ZZ(-1)]) == 2

  # Here k = F_25 and a^2 = 2, so a has order 8 and is a nonsquare in k.
  # As in the first case, O^* = k[i]^*, giving (25^2-1)/(25-1) = 26.
  A = quaternion_algebra(K, a, K(x))
  O = AlgebraOrders.order(A, finite_maximal_order(K), basis(A))
  @test AlgebraOrders._unit_group_modulo_scalars_order(O) == 26
end
