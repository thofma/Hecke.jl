# Class groups agree with known values and legacy orders, preserving coefficient ideals.
@testset "Locally free class groups" begin
  table = [i == j == k ? QQ(1) : QQ(0)
           for i in 1:2, j in 1:2, k in 1:2]
  A = StructureConstantAlgebra(QQ, table)
  M = AlgebraOrders.order(A, ZZ, basis(A))
  O = AlgebraOrders.order(A, ZZ, [one(A), 5*A[1]])
  @test is_trivial(locally_free_class_group(M))
  old = codomain(AlgebraOrders.to_old_world(O))
  C = locally_free_class_group(O)
  @test C isa FinGenAbGroup
  @test elementary_divisors(C) == [2]
  @test elementary_divisors(C) == elementary_divisors(locally_free_class_group(old))
  @test is_trivial(locally_free_class_group(M; GRH = false))
  P = AlgebraOrders.order(A, ZZ, [one(A), 15*A[1]])
  @test elementary_divisors(locally_free_class_group(P)) == [4]
  @test_throws MethodError locally_free_class_group(O, :center)

  B = matrix_algebra(QQ, 2)
  E = AlgebraOrders.order(B, ZZ,
        [B(QQ[1 0; 0 0]), B(QQ[0 1; 0 0]),
         B(QQ[0 0; 2 0]), B(QQ[0 0; 0 1])])
  @test is_trivial(locally_free_class_group(E))

  for (R, K, _) in algebra_order_test_rings()
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    @test is_trivial(locally_free_class_group(Z))
    C, f = locally_free_class_group_with_map(Z)
    @test is_trivial(C) && codomain(f) === C
    @test f(one(domain(f))) == zero(C)
    @test preimage(f, zero(C)) == one(domain(f))
  end
  F, t = rational_function_field(GF(5), "t")
  AF = matrix_algebra(F, 1)
  OF = AlgebraOrders.order(AF, parent(numerator(t)), basis(AF))
  @test is_trivial(locally_free_class_group(OF))
end

# Gluing two copies of F_2[t] modulo t^2 leaves the units of F_2[t]/(t^2).
@testset "Locally free class group of a nonmaximal function-field order" begin
  K, t = rational_function_field(GF(2), "t")
  A = structure_constant_algebra(polynomial(K, [0, 1, 1]))
  O = AlgebraOrders.order(A, parent(numerator(t)), [one(A), t^2*A[2]])
  @test elementary_divisors(locally_free_class_group(O)) == [2]
end

# Compute the center factors before decomposing the ambient algebra.
@testset "Cached center projections for locally free class groups" begin
  K, t = rational_function_field(GF(2), "t")
  B, to_matrix = StructureConstantAlgebra(matrix_algebra(K, 2))
  A, (a, b) = direct_product(B, B)
  O = AlgebraOrders.order(A, parent(numerator(t)),
        [[a(x) + b(x) for x in basis(B)]; [t^2*b(x) for x in basis(B)]])
  C, iota = center(A)
  DC = Hecke.product_decomposition(Hecke.Field, C)
  parts = decompose(C)
  D = Hecke.central_simple_decomposition(A)
  M = maximal_order(O)
  Z, _ = center(M)
  @test algebra(Z) === C
  DZ = Hecke.product_decomposition(Z)

  G, f = locally_free_class_group_with_map(O)
  @test elementary_divisors(G) == [2]
  @test maximal_order(O) === M
  @test center(M)[1] === Z
  @test decompose(C) === parts
  @test Hecke.product_decomposition(Hecke.Field, C) === DC
  @test Hecke.product_decomposition(Z) === DZ === f.class_maps[1].decomposition

  x = (t + 1)*a(one(B)) + b(one(B))
  n = Hecke.normred_over_center(x, iota)
  @test iota(n) == (t + 1)^2*a(one(B)) + b(one(B))
  for i in eachindex(Hecke.components(DZ))
    pi = Hecke.center_projection(D, i)
    @test pi === Hecke.projection(DC, i)
    @test codomain(pi) === Hecke.field(Hecke.components(DZ)[i])
    @test pi(n) == normred(Hecke.projection(D, i)(x))
  end

  y = preimage(to_matrix, codomain(to_matrix)(K[t + 1 0; 0 1]))
  I = contract(right_ideal(M, a(y) + b(one(B))), O)
  @test f(I) == G[1]
end

# Exponentiation produces locally free ideals from primes in each center component.
@testset "Locally free class group representatives" begin
  table = [QQ(i == j == k) for i in 1:4, j in 1:4, k in 1:4]
  A = StructureConstantAlgebra(QQ, table)
  e, h, k, l = basis(A)
  O = AlgebraOrders.order(A, ZZ, [e + h, 5*e, k + l, 5*k])
  C, f = locally_free_class_group_with_map(O)
  @test elementary_divisors(C) == [2, 2]
  M = maximal_order(O)
  F = contract(conductor(O, M; side = :twosided), O)
  for x in C
    I = preimage(f, x)
    @test base_ring(I) === O && is_right_ideal(I)
    @test f(I) == x
    @test is_coprime(I, F)
    @test all(p -> is_locally_free(I, p), keys(factor(Hecke.module_index(I, O))))
    @test all(e == 1 for (_, e) in factor(AlgebraOrders.normred_over_center(I*M)))
  end
  @test preimage(f, zero(C)) == right_ideal(O, 1)
  @test_throws ArgumentError preimage(f, zero(abelian_group([2, 2])))

  K, _ = quadratic_field(-5)
  B = matrix_algebra(K, 2)
  A, AtoB = Hecke.restrict_scalars(B, QQ)
  b = [preimage(AtoB, K(z)*g) for z in basis(maximal_order(K))
                             for g in basis(B)]
  O = AlgebraOrders.order(A, ZZ, b)
  @test is_maximal(O)
  C, f = locally_free_class_group_with_map(O)
  @test elementary_divisors(C) == [2]
  I = preimage(f, C[1])
  @test base_ring(I) === O && is_right_ideal(I) && !is_left_ideal(I)
  @test f(I) == C[1]
  N = AlgebraOrders.normred_over_center(I*maximal_order(O))
  @test length(factor(N)) == 1 && only(values(factor(N))) == 1
  @test all(p -> is_locally_free(I, p), keys(factor(Hecke.module_index(I, O))))

  for (R, K, _, _) in algebra_order_dedekind_test_rings()
    O = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    C, f = locally_free_class_group_with_map(O)
    @test preimage(f, zero(C)) == right_ideal(O, one(O))
  end
end

# Two components with isomorphic centers have different real ramification.
@testset "Nonsplit real places of center components" begin
  K, a = quadratic_field(5)
  H = quaternion_algebra(K, K(-1), a)
  B, BtoH = Hecke.restrict_scalars(H, QQ)
  S, _ = Hecke.restrict_scalars(matrix_algebra(K, 2), QQ)
  A, inclusions = direct_product(B, S)
  Z, ZtoA = center(A)
  DZ = Hecke.product_decomposition(Hecke.Field, Z)
  D = Hecke.central_simple_decomposition(A)
  a_center = preimage(ZtoA, inclusions[1](preimage(BtoH, H(a))))
  for i in 1:2
    pi = Hecke.projection(DZ, i)
    E = Hecke.component(D, pi)
    p = Hecke.projection(D, i)
    @test base_ring(E) === codomain(pi)
    @test all(p(ZtoA(z)) == pi(z)*one(E) for z in basis(Z))
    a_image = pi(a_center)
    expected = filter(p -> sign(a_image, p) < 0, real_places(codomain(pi)))
    @test length(expected) == (iszero(a_image) ? 0 : 1)
    @test AlgebraOrders._nonsplit_real_places(D, pi) == expected
  end
end

@testset "Locally free class groups with relative centers" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  C = fractional_ideal(ideal(R, 2, R(1 + a)))
  U = fractional_ideal(ideal(R, 1))
  A = matrix_algebra(K, 2)
  O = AlgebraOrders.order(lattice(A, R,
        pseudo_matrix(R, identity_matrix(K, 4), [U, C, inv(C), U])))
  err = try
    locally_free_class_group(O)
  catch e
    e
  end
  @test err isa MethodError && err.f === Hecke.ray_class_group
  @test_throws MethodError locally_free_class_group_with_map(O)

  K, _ = quadratic_field(5)
  A = matrix_algebra(K, 2)
  O = AlgebraOrders.order(A, maximal_order(K), basis(A))
  err = try
    locally_free_class_group(O)
  catch e
    e
  end
  @test err isa MethodError && err.f === Hecke.schur_index
end

@testset "Locally free class group discrete logarithms" begin
  A = group_algebra(QQ, abelian_group([2]))
  center(A)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  C, f = locally_free_class_group_with_map(O)
  @test is_trivial(C)
  @test Hecke.order(domain(f)) === O
  @test codomain(f) === C
  for n in (1, 2, 3, 6)
    @test iszero(f(right_ideal(O, n)))
  end
  L = QQ(1, 3)*AlgebraOrders.underlying_lattice(right_ideal(O, 2))
  @test iszero(f(L))
  P = AlgebraOrders.order(A, ZZ, basis(A))
  @test_throws ArgumentError f(right_ideal(P, 1))
  @test_throws ArgumentError f(right_ideal(O, 0))
  S = AlgebraOrders.order(A, ZZ, [one(A), 2*A[2]])
  _, fs = locally_free_class_group_with_map(S)
  @test iszero(fs(right_ideal(S, 2)))

  B = group_algebra(QQ, abelian_group([20]))
  Q = AlgebraOrders.order(B, ZZ, basis(B))
  _, fq = locally_free_class_group_with_map(Q)
  @test iszero(fq(right_ideal(Q, 5)))

  @with_gap begin
    B = group_algebra(QQ, small_group(8, 4))
    Q = AlgebraOrders.order(B, ZZ, basis(B))
    D, g = locally_free_class_group_with_map(Q)
    @test elementary_divisors(D) == [2]
    @test elementary_divisors(D) == elementary_divisors(
      locally_free_class_group(codomain(AlgebraOrders.to_old_world(Q))))
    @test iszero(g(right_ideal(Q, 2)))
    J = preimage(g, D[1])
    @test g(J) == D[1]
    @test is_locally_free(J, 2)

    Qt, t = QQ["t"]
    K, a = number_field(t^8 - 3*t^7 + 22*t^6 - 60*t^5 + 201*t^4 -
                       450*t^3 + 1528*t^2 - 3069*t + 4561, "a")
    G, mG = automorphism_group(K)
    V, KtoV = galois_module(K, mG; normal_basis_generator = a)
    A = algebra(V)
    fl, to_regular = Hecke.is_isomorphic_with_isomorphism(
                       V, Hecke.regular_module(A))
    @test fl
    O = AlgebraOrders.order(A, ZZ, basis(A))
    bs = [A(coordinates(to_regular(KtoV(K(b)))))
          for b in basis(lll(maximal_order(K)))]
    L = lattice(A, O, lattice(A, ZZ, bs); side = :right)
    C, f = locally_free_class_group_with_map(O)
    @test elementary_divisors(C) == [2]
    @test f(L) == C[1]
    @test f(3*L) == f(L)
    OO = codomain(AlgebraOrders.to_old_world(O))
    D, h = locally_free_class_group_with_disc_log(OO)
    @test h(image(AlgebraOrders.to_old_world(O), L)) == D[1]
  end
end

@testset "Classes of ideals meeting the conductor" begin
  # Only two components of the center meet the conductor at 5.
  table = [i == j == k ? QQ(1) : QQ(0)
           for i in 1:3, j in 1:3, k in 1:3]
  A = StructureConstantAlgebra(QQ, table)
  e, h, k = basis(A)
  O = AlgebraOrders.order(A, ZZ, [e + h, 5*e, k])
  C, f = locally_free_class_group_with_map(O)
  I = right_ideal(O, lattice(A, ZZ, [10*e + 5*h, 25*e, k]))
  @test elementary_divisors(C) == [2]
  @test f(I) == C[1]
  @test f(5*AlgebraOrders.underlying_lattice(I)) == f(I)
  J = right_ideal(O, lattice(A, ZZ, [5*e, 5*h, k]))
  @test_throws ArgumentError f(J)
end

@testset "Coprime representatives over function-field coefficients" begin
  K, t = rational_function_field(GF(7), "t")
  R = parent(numerator(t))
  A = matrix_algebra(K, 1)
  O = AlgebraOrders.order(A, R, basis(A))
  primes = [ideal(R, numerator(t)), ideal(R, numerator(t^2 + 1))]
  L = AlgebraOrders.underlying_lattice(right_ideal(O, t*(t^2 + 1)))
  I = AlgebraOrders._coprime_right_ideal(O, L, primes, idempotents(primes),
                                        prod(primes))
  M, N = AlgebraOrders.underlying_module(O), AlgebraOrders.underlying_module(I)
  @test issubset(N, M)
  @test all(p -> is_equal_locally(N, M, p), primes)
end

# Clear denominators over both the polynomial ring and its integral closure.
@testset "Coprime representatives with no conductor primes" begin
  F, t = rational_function_field(GF(7), "t")
  K, _ = function_field(polynomial(F, [t, 0, 1]))
  for (K, R) in ((F, parent(numerator(t))), (K, finite_maximal_order(K)))
    A = matrix_algebra(K, 1)
    O = AlgebraOrders.order(A, R, basis(A))
    U = AlgebraOrders.underlying_lattice(O)
    L = lattice(A, O, inv(K(t))*U; side = :right)
    I = AlgebraOrders._coprime_right_ideal(O, L, ideal_type(R)[],
                                          elem_type(R)[], ideal(R, one(R)))
    @test issubset(Hecke.coefficient_lattice(I), U)
    @test !iszero(I)
  end

  A = matrix_algebra(QQ, 1)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  _, f = locally_free_class_group_with_map(O)
  L = lattice(A, O, QQ(1, 2)*AlgebraOrders.underlying_lattice(O); side = :right)
  @test iszero(f(L))
end
