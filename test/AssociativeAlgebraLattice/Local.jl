# Local maps are checked through their images and their module action.
@testset "Local module lattices over PIDs" begin
  F, t = rational_function_field(GF(7), "t")
  for (R, K, p) in ((ZZ, QQ, ZZ(2)),
                     (parent(numerator(t)), F, numerator(t)),
                     (localization(F, degree), F,
                      localization(F, degree)(inv(t))))
    A = matrix_algebra(K, 1)
    O = Hecke.AssociativeAlgebraOrders.order(A, R, basis(A))
    V = Hecke.free_module(A, 2)
    L = lattice(V, O, identity_matrix(K, 2))
    pi = K(p)
    M = lattice(V, O, matrix(K, [pi 0; 0 1]))
    E, f = Hecke.endomorphism_algebra(V)
    T = Hecke.endomorphism_ring(f, M)
    @test T === Hecke.endomorphism_ring(M)
    @test base_ring(T) === R
    @test algebra(T) === E
    @test one(E) in T
    @test E(K[0 inv(pi); 0 0]) in T
    @test E(K[0 0; pi 0]) in T
    @test !(E(K[0 0; 1 0]) in T)
    for e in (one(E), E(K[0 inv(pi); 0 0]), E(K[0 0; pi 0]))
      @test issubset(image(f(e), M), M)
    end

    for N in (M, inv(pi)*M)
      flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, N, p)
      @test flag
      @test domain(g) === codomain(g) === V
      @test !iszero(det(matrix(g)))
      @test issubset(image(g, L), N)
      @test Hecke.is_equal_locally(image(g, L), N, p)
      @test Hecke.is_equal_locally(image(inv(g), N), L, p)
      @test base_ring(image(g, L)) === O
      x = V([K(1), K(1)])
      @test g(x*one(A)) == g(x)*one(A)
      @test is_locally_isomorphic(N, L, p)
    end

    Z = Hecke.zero_map(V, V)
    @test iszero(image(Z, M))
    @test base_ring(image(Z, M)) === O
    @test_throws ArgumentError Hecke.endomorphism_ring(Hecke.zero_lattice(V, O))
    @test_throws ArgumentError is_locally_isomorphic(L,
      Hecke.zero_lattice(V, O), p)
    @test_throws ArgumentError is_locally_isomorphic(
      Hecke.coefficient_lattice(L), Hecke.coefficient_lattice(M), p)
    W = Hecke.free_module(A, 2)
    @test_throws ArgumentError image(Hecke.zero_map(W, W), L)
    @test_throws ArgumentError is_locally_isomorphic(L,
      lattice(W, O, identity_matrix(K, 2)), p)
    W0 = Hecke.Amodule(A, [zero_matrix(K, 0, 0) for _ in basis(A)])
    L0 = Hecke.zero_lattice(W0, O)
    T0 = Hecke.endomorphism_ring(L0)
    @test iszero(dim(algebra(T0)))
    flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L0, L0, p)
    @test flag
    @test image(g, L0) == L0
    @test is_locally_isomorphic(L0, L0, p)
  end
end

@testset "Module local maps over function-field Dedekind orders" begin
  kt, t = rational_function_field(GF(5), "t")
  K, = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                       cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    s = base_ring(R) isa PolyRing ? t : inv(t)
    p = first(prime_decomposition(R, base_ring(R)(s)))[1]
    A = matrix_algebra(K, 1)
    O = Hecke.AssociativeAlgebraOrders.order(A, R, basis(A))
    V = Hecke.free_module(A, 2)
    L = lattice(V, O, identity_matrix(K, 2))
    U = fractional_ideal(ideal(R, one(K)))
    M = lattice(V, O, pseudo_matrix(R, identity_matrix(K, 2),
                                    [U, fractional_ideal(p)]))
    E, f = Hecke.endomorphism_algebra(V)
    T = Hecke.endomorphism_ring(f, M)
    @test base_ring(T) === R
    @test one(E) in T
    @test E(K[0 K(s); 0 0]) in T
    @test issubset(image(f(E(K[0 K(s); 0 0])), M), M)
    flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, M, p)
    @test flag
    @test Hecke.is_equal_locally(image(g, L), M, p)
    @test Hecke.is_equal_locally(image(inv(g), M), L, p)
  end
end

@testset "Nonisomorphic module lattices at a bad prime" begin
  A = matrix_algebra(QQ, [matrix(QQ, [1 0; 0 0]),
                          matrix(QQ, [0 0; 0 1])]; isbasis = true)
  O = Hecke.AssociativeAlgebraOrders.order(A, ZZ,
        [one(A), A(QQ[1 0; 0 -1])])
  V = Hecke.Amodule(A, matrix.(basis(A)))
  L = lattice(V, O, identity_matrix(QQ, 2))
  M = lattice(V, O, matrix(QQ, [1 1; 0 2]))
  flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, M, ZZ(2))
  @test !flag
  @test iszero(matrix(g))
  @test !is_locally_isomorphic(M, L, ZZ(2))
  flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, M, ZZ(3))
  @test flag
  @test Hecke.is_equal_locally(image(g, L), M, ZZ(3))
  x = V([QQ(1), QQ(2)])
  for a in basis(A)
    @test g(x*a) == g(x)*a
  end
end

@testset "Local isomorphisms of noncommutative order lattices" begin
  A = matrix_algebra(QQ, 2)
  O = Hecke.AssociativeAlgebraOrders.order(A, ZZ, basis(A))
  V = Hecke.regular_module(A)
  L = lattice(V, O, identity_matrix(QQ, dim(V)))
  B = representation_matrix(A(QQ[2 0; 0 1]), :left)
  M = lattice(V, O, B)
  flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, M, ZZ(2))
  @test flag
  @test Hecke.is_equal_locally(image(g, L), M, ZZ(2))
  x = V(QQ.(1:dim(V)))
  for a in basis(A)
    @test g(x*a) == g(x)*a
  end
end

@testset "Module endomorphisms with nonprincipal coefficients" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  p = ideal(R, 2, R(1 + a))
  J = fractional_ideal(p)
  @test !is_principal(p)
  A = matrix_algebra(K, 1)
  O = Hecke.AssociativeAlgebraOrders.order(A, R, basis(A))
  V = Hecke.free_module(A, 2)
  U = fractional_ideal(ideal(R, 1))
  L = lattice(V, O, identity_matrix(K, 2))
  M = lattice(V, O, pseudo_matrix(R, identity_matrix(K, 2), [U, J]))
  E, f = Hecke.endomorphism_algebra(V)
  T = Hecke.endomorphism_ring(f, M)
  @test base_ring(T) === R
  @test algebra(T) === E
  @test one(E) in T
  @test E(K[0 2; 0 0]) in T
  @test !(E(K[0 1; 0 0]) in T)
  @test E(K[0 0; 1 0]) in T
  for e in (one(E), E(K[0 2; 0 0]), E(K[0 0; 1 0]))
    @test issubset(image(f(e), M), M)
  end
  flag, g = Hecke.is_locally_isomorphic_with_isomorphism(L, M, p)
  @test flag
  @test Hecke.is_equal_locally(image(g, L), M, p)
  @test Hecke.is_equal_locally(image(inv(g), M), L, p)
end
