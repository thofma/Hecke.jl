# Embedded modules support arithmetic and conversion to integral ideals.
@testset "polynomial PID" begin
  K, x = rational_function_field(QQ, "x")
  R = parent(numerator(x))
  M = Hecke.embedded_module(R, K, K[x 0; 0 1])

  @test rank(M) == 2
  @test typeof(x)[x, x + 1] in M
  @test !(typeof(x)[K(1), K(0)] in M)
  @test !(typeof(x)[x, inv(x)] in M)

  N = Hecke.embedded_module(R, K, identity_matrix(K, 2))
  @test M + N == N
  @test intersect(M, N) == M
end

# Intersections use the rank of the sum when the input spans differ.
@testset "Dedekind intersections with different spans" begin
  K, a = quadratic_field(-5)
  for R in (maximal_order(K), maximal_order(Hecke.GenOrd(ZZ, K)))
    I = fractional_ideal(ideal(R, ZZ(2), R(a + 1)))
    U = fractional_ideal(ideal(R, one(R)))
    M = Hecke.embedded_module(R, K,
      pseudo_matrix(R, K[1 0 0; 0 1 0], [I, U]))
    N = Hecke.embedded_module(R, K,
      pseudo_matrix(R, K[0 1 0; 0 0 1], [I, U]))
    L = Hecke.embedded_module(R, K,
      pseudo_matrix(R, K[0 1 0], [I]))
    @test intersect(M, N) == L
    @test intersect(N, M) == L
    @test intersect(M, L) == L
    @test intersect(N, L) == L
    P = Hecke.embedded_module(R, K,
      pseudo_matrix(R, K[1 0 0], [I]))
    @test iszero(rank(intersect(P, L)))
    @test intersect(P, P) == P
  end
end

# Linear images preserve coefficient modules under singular ambient maps.
@testset "Images under ambient linear maps" begin
  function test_linear_image(M, N, A, expected)
    f = Hecke.EmbeddedModules.linear_image
    R, K = Hecke.ring(M), Hecke.overring(M)
    basis_data = Hecke.EmbeddedModules._basis_data
    V = Hecke.overstructure(expected)
    original_A, original_M = deepcopy(A), deepcopy(basis_data(M))
    L = @inferred f(M, A; overstructure = V)
    @test L == expected
    @test Hecke.ring(L) === R && Hecke.overring(L) === K
    @test Hecke.overstructure(L) === V
    @test Hecke.overstructure(f(M, A)) === nothing
    @test rank(L) == 1 && Hecke.ambient_rank(L) == 2
    @test image(Hecke._hom_from_ambient_matrix(M, L, A)) == L
    @test f(M + N, A) == f(M, A) + f(N, A)
    B = K[1; 0;;]
    @test f(M, A*B) == f(f(M, A), B)
    @test issubset(f(N, A), f(M, A))
    p = A[1, 2]
    @test f(p*M, A) == p*f(M, A)
    @test inv(p)*(p*M) == M
    @test M*p == p*M
    @test iszero(rank(0*M))
    @test Hecke.overstructure(0*M) === Hecke.overstructure(M)
    @test_throws ArgumentError GF(11)(1)*M
    @test f(M, identity_matrix(K, 3);
            overstructure = Hecke.overstructure(M)) == M
    Z = Hecke.embedded_module(R, K, zero_matrix(K, 0, 2))
    @test f(M, zero_matrix(K, 3, 2)) == Z
    Z3 = Hecke.embedded_module(R, K, zero_matrix(K, 0, 3))
    @test f(Z3, A) == Z
    @test f(Z3, zero_matrix(K, 3, 2)) == Z
    @test f(M, zero_matrix(K, 3, 0)) ==
          Hecke.embedded_module(R, K, zero_matrix(K, 0, 0))
    Z0 = Hecke.embedded_module(R, K, zero_matrix(K, 0, 0))
    @test f(Z0, zero_matrix(K, 0, 2)) == Z
    @test f(Z0, zero_matrix(K, 0, 0)) == Z0
    @test_throws ArgumentError f(M, zero_matrix(ZZ, 3, 2))
    @test_throws ArgumentError f(M, zero_matrix(K, 2, 2))
    @test_throws ArgumentError f(Z3, zero_matrix(K, 2, 2))
    @test A == original_A && basis_data(M) == original_M
  end

  F, t = rational_function_field(GF(7), "t")
  for (R, K, p) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    V = Ref(:source_space)
    M = Hecke.embedded_module(R, K, K[inv(p) 0 0; 0 1 0; 0 0 p];
                             overstructure = V)
    N = Hecke.embedded_module(R, K, K[0 1 0]; overstructure = V)
    A = K[1 p; p p^2; 0 0]
    expected = Hecke.embedded_module(R, K, K[inv(p) 1];
                                    overstructure = Ref(:target_space))
    test_linear_image(M, N, A, expected)
  end

  function test_dedekind_linear_image(R, K, I, p)
    U = fractional_ideal(ideal(R, one(R)))
    V = Ref(:source_space)
    M = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[inv(p) 0 0; 0 1 0; 0 0 p], [I, U, U]);
          overstructure = V)
    N = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[0 1 0], [U]); overstructure = V)
    A = K[1 p; p p^2; 0 0]
    expected = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1 p], [inv(p)*I + p*U]);
          overstructure = Ref(:target_space))
    test_linear_image(M, N, A, expected)
    @test Hecke.EmbeddedModules.linear_image(M, K[1 0; 0 1; 0 0]) ==
          Hecke.embedded_module(R, K,
            pseudo_matrix(R, K[inv(p) 0; 0 1], [I, U]))
  end

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(I))
  test_dedekind_linear_image(R, K, I, K(2))
  R = maximal_order(Hecke.GenOrd(ZZ, K))
  I = fractional_ideal(first(prime_decomposition(R, ZZ(2)))[1])
  test_dedekind_linear_image(R, K, I, K(2))

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                        cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    p = base_ring(R) isa PolyRing ? t : inv(t)
    I = fractional_ideal(first(prime_decomposition(R, base_ring(R)(p)))[1])
    test_dedekind_linear_image(R, K, inv(K(p))*I, K(p))
  end
end

# Rational intersections retain integral relations and pseudo-basis ideals.
@testset "Intersections with rational spaces" begin
  function test_rational_intersection(M, L, line, G, p)
    R, K = Hecke.ring(M), Hecke.overring(M)
    basis_data = Hecke.EmbeddedModules._basis_data
    V = Hecke.overstructure(M)
    f = Hecke.intersect_with_rational_space
    B = vcat(G[1:1, :] + G[2:2, :], G[3:3, :])
    original_B, original_M = deepcopy(B), deepcopy(basis_data(M))
    N = @inferred f(M, B)
    @test N == L
    @test Hecke.ring(N) === R && Hecke.overring(N) === K
    @test Hecke.overstructure(N) === V
    @test Hecke.ambient_rank(N) == Hecke.ambient_rank(M) == 3
    @test rank(N) == 2
    @test issubset(N, M)
    Q = kernel(B; side = :right)
    @test iszero(matrix(basis_data(N))*Q)
    @test rank(N) == rank(M) + rank(B) -
                    rank(vcat(matrix(basis_data(M)), B))
    U = K[inv(p) 1; 0 p^2]
    @test f(M, U*B) == N
    @test f(M, vcat(B, B[1:1, :] + B[2:2, :],
                   zero_matrix(K, 1, 3))) == N
    @test f(M + M, B) == N
    @test f(N, B) == N
    @test f(M, B[1:1, :]) == line
    @test f(N, B[1:1, :]) == line
    @test f(line, B) == line
    @test iszero(rank(f(N, G[1:1, :])))
    @test iszero(rank(f(line, G[1:1, :])))

    Z = Hecke.embedded_module(R, K, zero_matrix(K, 0, 3);
                             overstructure = V)
    @test f(M, zero_matrix(K, 0, 3)) == Z
    @test f(M, zero_matrix(K, 2, 3)) == Z
    @test f(M, identity_matrix(K, 3)) === M
    @test f(Z, B) === Z
    for (a, b, c) in ((0, 0, 0), (1, 0, 0), (p, 0, 0), (1, 1, 0),
                       (inv(p), inv(p), 0), (p, p, 0), (0, 0, 1),
                       (1, 0, 1))
      v = (matrix(K, 1, 3, K.([a, b, c]))*G)[1, :]
      vQ = matrix(K, 1, 3, v)*Q
      @test (v in N) == (v in M && iszero(vQ))
      @test (v in N) == (v in M && [p*x for x in v] in N)
    end
    @test B == original_B && basis_data(M) == original_M
    @test_throws ArgumentError f(M, zero_matrix(ZZ, 1, 3))
    @test_throws ArgumentError f(M, zero_matrix(K, 1, 4))
    @test_throws ArgumentError f(Z, zero_matrix(K, 0, 4))
    Z0 = Hecke.embedded_module(R, K, zero_matrix(K, 0, 0);
                              overstructure = V)
    @test f(Z0, zero_matrix(K, 0, 0)) === Z0
    @test f(Z0, zero_matrix(K, 2, 0)) === Z0
  end

  F, t = rational_function_field(GF(7), "t")
  for (R, K, p) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    V = Ref(:coordinate_space)
    G = K[1 inv(p) 0; 0 1 inv(p); 0 0 1]
    M = Hecke.embedded_module(R, K, K[p 0 0; 0 inv(p) 0; 0 0 inv(p^2)]*G;
                             overstructure = V)
    L = Hecke.embedded_module(R, K, K[p p 0; 0 0 inv(p^2)]*G;
                             overstructure = V)
    line = Hecke.embedded_module(R, K, K[p p 0]*G; overstructure = V)
    test_rational_intersection(M, L, line, G, p)
    E = Hecke.embedded_module(R, K, identity_matrix(K, 2))
    axis = Hecke.embedded_module(R, K, K[1 0])
    @test Hecke.intersect_with_rational_space(E, K[p 0]) == axis
  end

  function test_dedekind_rational_intersection(R, K, I, p, a)
    U = fractional_ideal(ideal(R, one(R)))
    V = Ref(:coordinate_space)
    G = K[1 a/p 0; 0 1 inv(p); 0 0 1]
    P = K[inv(p) 0 0; 0 1 0; 0 0 inv(p^2)]*G
    M = Hecke.embedded_module(R, K, pseudo_matrix(R, P, [I, I, U]);
                             overstructure = V)
    L = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1 1 0; 0 0 inv(p^2)]*G, [I, U]);
          overstructure = V)
    line = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1 1 0]*G, [I]); overstructure = V)
    test_rational_intersection(M, L, line, G, p)
    M2 = Hecke.embedded_module(R, K,
           pseudo_matrix(R, p*P, [inv(p)*I, inv(p)*I, inv(p)*U]);
           overstructure = V)
    @test M2 == M
    B = vcat(G[1:1, :] + G[2:2, :], G[3:3, :])
    @test Hecke.intersect_with_rational_space(M2, B) == L
  end

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(I))
  test_dedekind_rational_intersection(R, K, I, K(2), a)
  R = maximal_order(Hecke.GenOrd(ZZ, K))
  I = fractional_ideal(first(prime_decomposition(R, ZZ(2)))[1])
  test_dedekind_rational_intersection(R, K, I, K(2), a)

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    q = base_ring(R) isa PolyRing ? t : inv(t)
    I = fractional_ideal(first(prime_decomposition(R,
                                          base_ring(R)(q)))[1])
    test_dedekind_rational_intersection(R, K, I, K(q), a)
  end
end

# Ambient preimages preserve fractional modules and pseudo-basis ideals.
@testset "Preimages under injective ambient maps" begin
  function test_ambient_preimage(M, expected, line, G, p)
    R, K = Hecke.ring(M), Hecke.overring(M)
    basis_data = Hecke.EmbeddedModules._basis_data
    V = Hecke.overstructure(expected)
    B = vcat(G[1:1, :] + G[2:2, :], G[3:3, :])
    original_B, original_M = deepcopy(B), deepcopy(basis_data(M))
    N = @inferred preimage(B, M; overstructure = V)
    @test N == expected
    @test Hecke.ring(N) === R && Hecke.overring(N) === K
    @test Hecke.overstructure(N) === V
    @test Hecke.ambient_rank(N) == 2 && rank(N) == 2
    @test Hecke.overstructure(preimage(B, M)) === nothing
    J = Hecke.intersect_with_rational_space(M, B)
    f = Hecke._hom_from_ambient_matrix(N, M, B)
    @test image(f) == J
    @test is_injective(f)
    @test preimage(B, J; overstructure = V) == N
    @test preimage(identity_matrix(K, 3), M;
                   overstructure = Hecke.overstructure(M)) == M
    U = K[p 1; 0 inv(p)]
    NU = preimage(U*B, M; overstructure = V)
    @test preimage(U, N; overstructure = V) == NU
    @test image(Hecke._hom_from_ambient_matrix(NU, N, U)) == N

    A = K[1 0]
    W = Hecke.overstructure(line)
    @test preimage(A, N; overstructure = W) == line
    @test preimage(A*B, M; overstructure = W) == line
    L = Hecke.intersect_with_rational_space(M, B[1:1, :])
    @test preimage(B, L; overstructure = V) ==
          image(Hecke._hom_from_ambient_matrix(line, N, A))
    disjoint = preimage(G[1:1, :], L; overstructure = W)
    @test iszero(rank(disjoint)) && Hecke.ambient_rank(disjoint) == 1
    @test Hecke.overstructure(disjoint) === W

    for (s, t) in ((0, 0), (1, 0), (p, 0), (inv(p), 0), (0, 1),
                    (0, p), (0, inv(p^2)), (p, inv(p^2)),
                    (B[1, 2], inv(p)))
      x = K.([s, t])
      y = (matrix(K, 1, 2, x)*B)[1, :]
      @test (x in N) == (y in M)
    end

    Z = Hecke.embedded_module(R, K, zero_matrix(K, 0, 3);
                             overstructure = Hecke.overstructure(M))
    ZN = preimage(B, Z; overstructure = V)
    @test iszero(rank(ZN)) && Hecke.ambient_rank(ZN) == 2
    @test Hecke.overstructure(ZN) === V
    @test Hecke.ring(ZN) === R && Hecke.overring(ZN) === K
    Z0 = preimage(zero_matrix(K, 0, 3), M; overstructure = W)
    @test rank(Z0) == Hecke.ambient_rank(Z0) == 0
    @test Hecke.overstructure(Z0) === W
    ZZ0 = Hecke.embedded_module(R, K, zero_matrix(K, 0, 0))
    @test preimage(zero_matrix(K, 0, 0), ZZ0) == ZZ0
    @test B == original_B && basis_data(M) == original_M
    @test_throws ArgumentError preimage(zero_matrix(ZZ, 1, 3), M)
    @test_throws ArgumentError preimage(zero_matrix(K, 1, 4), M)
    @test_throws ArgumentError preimage(vcat(B, B[1:1, :]), M)
    @test_throws ArgumentError preimage(zero_matrix(K, 1, 3), M)
    @test_throws ArgumentError preimage(zero_matrix(K, 1, 3), Z)
    @test_throws ArgumentError preimage(zero_matrix(K, 1, 0), ZZ0)
  end

  F, t = rational_function_field(GF(7), "t")
  for (R, K, p) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    V, W = Ref(:source), Ref(:line)
    G = K[1 inv(p) 0; 0 1 inv(p); 0 0 1]
    M = Hecke.embedded_module(R, K, K[p 0 0; 0 inv(p) 0; 0 0 inv(p^2)]*G;
                             overstructure = Ref(:target))
    N = Hecke.embedded_module(R, K, K[p 0; 0 inv(p^2)]; overstructure = V)
    line = Hecke.embedded_module(R, K, K[p;;]; overstructure = W)
    test_ambient_preimage(M, N, line, G, p)
    unit = Hecke.embedded_module(R, K, K[1;;])
    fractional = Hecke.embedded_module(R, K, K[inv(p);;])
    @test preimage(K[p;;], unit) == fractional
  end

  function test_dedekind_ambient_preimage(R, K, I, p, a)
    U = fractional_ideal(ideal(R, one(R)))
    V, W = Ref(:source), Ref(:line)
    G = K[1 a/p 0; 0 1 inv(p); 0 0 1]
    M = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[inv(p) 0 0; 0 1 0; 0 0 inv(p^2)]*G,
                        [I, I, U]); overstructure = Ref(:target))
    N = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1 0; 0 inv(p^2)], [I, U]);
          overstructure = V)
    line = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1;;], [I]); overstructure = W)
    test_ambient_preimage(M, N, line, G, p)
    ideal_module = Hecke.embedded_module(R, K,
                     pseudo_matrix(R, K[1;;], [I]))
    for c in (p, a/p)
      expected = Hecke.embedded_module(R, K,
                      pseudo_matrix(R, K[inv(c);;], [I]))
      @test preimage(K[c;;], ideal_module) == expected
    end
  end

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(I))
  test_dedekind_ambient_preimage(R, K, I, K(2), a)
  R = maximal_order(Hecke.GenOrd(ZZ, K))
  I = fractional_ideal(first(prime_decomposition(R, ZZ(2)))[1])
  test_dedekind_ambient_preimage(R, K, I, K(2), a)

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    q = base_ring(R) isa PolyRing ? t : inv(t)
    I = fractional_ideal(first(prime_decomposition(R,
                                          base_ring(R)(q)))[1])
    test_dedekind_ambient_preimage(R, K, I, K(q), a)
  end
end

@testset "Ideal multiplication over Dedekind domains" begin
  function test_ideal_multiplication(O, p, q)
    K = parent(q)
    I = inv(K(q))*fractional_ideal(p)
    ambient = nothing
    M = Hecke.embedded_module(O, K, pseudo_matrix(O, K[1 0 0; 0 1 0], [I, I]);
                             overstructure = ambient, is_basis_matrix = true)
    for J in (p, I)
      N = J*M
      @test N == M*J
      @test Hecke.ring(N) === O
      @test Hecke.overring(N) === K
      @test Hecke.overstructure(N) === ambient
      @test Hecke.ambient_rank(N) == 3
      @test rank(N) == rank(M)
      @test (J*p)*M == J*(p*M)
      @test (J + p)*M == J*M + p*M
    end
    @test ideal(O, one(O))*M == M
    @test fractional_ideal(ideal(O, one(O)))*M == M
    for J in (ideal(O, zero(O)), fractional_ideal(ideal(O, zero(O))))
      Z = J*M
      @test iszero(rank(Z))
      @test Hecke.ambient_rank(Z) == 3
      @test Hecke.overstructure(Z) === ambient
      @test p*Z == Z
    end
    @test kernel(last(Hecke.quotient_vector_space(M, p))) == p*M
    L = Hecke.embedded_module(O, K, pseudo_matrix(O, K[1;;],
                             [fractional_ideal(p)]))
    @test (@inferred ideal(O, L)) == p
    @test ideal(O, Hecke.zero_embedded_module(O, K, 1)) == ideal(O, zero(O))
    @test_throws ArgumentError ideal(O, M)
    F = Hecke.embedded_module(O, K, K[inv(q);;])
    @test_throws ArgumentError ideal(O, F)
    L, _ = quadratic_field(-1)
    @test_throws ArgumentError ideal(maximal_order(L), 2)*M
  end

  K, _ = quadratic_field(-5)
  for O in (maximal_order(K), maximal_order(Hecke.GenOrd(ZZ, K)))
    p = first(prime_decomposition(O, ZZ(3)))[1]
    test_ideal_multiplication(O, p, K(3))
  end

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, _ = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  for O in (finite_maximal_order(K), infinite_maximal_order(K))
    q = base_ring(O) isa PolyRing ? t : inv(t)
    p = first(prime_decomposition(O, base_ring(O)(q)))[1]
    test_ideal_multiplication(O, p, K(q))
  end
end

@testset "PID modules as integral ideals" begin
  F, t = rational_function_field(GF(7), "t")
  for (R, K, c) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    M = Hecke.embedded_module(R, K, K[c;;])
    @test (@inferred ideal(R, M)) == ideal(R, R(c))
    @test ideal(R, Hecke.zero_embedded_module(R, K, 1)) == ideal(R, zero(R))
    @test_throws ArgumentError ideal(R,
      Hecke.embedded_module(R, K, K[inv(c);;]))
    @test_throws ArgumentError ideal(R,
      Hecke.embedded_module(R, K, identity_matrix(K, 2)))
    @test_throws ArgumentError ideal(K, M)
  end
end

@testset "degree localization" begin
  K, x = rational_function_field(QQ, "x")
  R = localization(K, degree)
  M = Hecke.embedded_module(R, K, K[1//x 0; 0 1])

  @test Hecke.ring(M) === R
  @test Hecke.overring(M) === K
  @test basis_matrix(M) == K[1//x 0; 0 1]
  @test typeof(x)[inv(x), (x + 1)//x] in M
  @test typeof(x)[inv(x)^2, K(0)] in M
  @test !(typeof(x)[K(1), K(0)] in M)
  @test !(typeof(x)[inv(x), x] in M)

  N = Hecke.embedded_module(R, K, identity_matrix(K, 2))
  @test M + N == N
  @test intersect(M, N) == M
end

# Coordinate duality and bilinear operations preserve coefficient ideals.
@testset "Module duality and bilinear operations" begin
  function test_dual_bilinear_modules(M, N)
    R, K = Hecke.ring(M), Hecke.overring(M)
    basis_data = Hecke.EmbeddedModules._basis_data
    V = Hecke.overstructure(M)
    D, F = dual(M), dual(N)
    @test dual(M) === D
    @test dual(D) === M
    @test Hecke.ring(D) === R && Hecke.overring(D) === K
    @test Hecke.overstructure(D) !== V
    @test dual(M + N) == intersect(D, F)
    @test dual(intersect(M, N)) == D + F
    @test Hecke.overstructure(dual(D + F)) === V

    tensor = (x, y) -> [x[1]*y[1], x[1]*y[2], x[2]*y[1], x[2]*y[2]]
    T = Hecke.EmbeddedModules.bilinear_image(M, N, tensor, 4)
    U = Hecke.EmbeddedModules.bilinear_image(D, F, tensor, 4;
                          overstructure = Hecke.overstructure(dual(T)))
    @test dual(T) == U
    @test rank(T) == Hecke.ambient_rank(T) == 4

    unit = Hecke.embedded_module(R, K, identity_matrix(K, 1))
    pairing = (x, y) -> [sum(x[i]*y[i] for i in eachindex(x);
                            init = zero(K))]
    @test Hecke.EmbeddedModules.bilinear_image(M, D, pairing, 1) == unit
    C = Hecke.EmbeddedModules.bilinear_preimage(unit, M, pairing, 2;
                                   overstructure = Hecke.overstructure(D))
    @test C == D
    Z = Hecke.EmbeddedModules.bilinear_image(M, N,
                  (x, y) -> [zero(K), zero(K)], 2; overstructure = V)
    @test iszero(rank(Z)) && Hecke.ambient_rank(Z) == 2
    Q = Hecke.EmbeddedModules.bilinear_image(M, N,
                  (x, y) -> [x[1]*y[1], zero(K)], 2; overstructure = V)
    @test rank(Q) == 1 && Hecke.ambient_rank(Q) == 2
    @test_throws ArgumentError dual(Q)
    @test_throws ArgumentError Hecke.EmbeddedModules.bilinear_preimage(
                              unit, M, (x, y) -> [zero(K)], 2)
    @test_throws ArgumentError Hecke.EmbeddedModules.bilinear_image(
                              M, N, tensor, -1)
    @test_throws ArgumentError Hecke.EmbeddedModules.bilinear_image(
                              M, N, tensor, 3)

    zero_dim = Hecke.zero_embedded_module(R, K, 0)
    @test dual(dual(zero_dim)) === zero_dim
    B = Hecke.EmbeddedModules.bilinear_image(zero_dim, zero_dim,
                         (x, y) -> error("No generators to evaluate"), 0)
    @test rank(B) == Hecke.ambient_rank(B) == 0
  end

  F, t = rational_function_field(GF(7), "t")
  for (R, K, p) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    V = Ref(:coordinate_space)
    M = Hecke.embedded_module(R, K, K[p 0; 0 inv(p)]; overstructure = V)
    N = Hecke.embedded_module(R, K, K[1 1; 0 p^2]; overstructure = V)
    test_dual_bilinear_modules(M, N)
  end

  K, a = quadratic_field(-5)
  for R in (maximal_order(K), maximal_order(Hecke.GenOrd(ZZ, K)))
    I = R isa Hecke.AbsNumFieldOrder ?
      fractional_ideal(ideal(R, 2, R(1 + a))) :
      fractional_ideal(first(prime_decomposition(R, ZZ(2)))[1])
    U = fractional_ideal(ideal(R, one(R)))
    V = Ref(:coordinate_space)
    M = Hecke.embedded_module(R, K, pseudo_matrix(R, K[1 a/4; 0 2], [I, U]);
                             overstructure = V)
    N = Hecke.embedded_module(R, K, K[1 1; 0 4]; overstructure = V)
    test_dual_bilinear_modules(M, N)
  end

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    q = base_ring(R) isa PolyRing ? t : inv(t)
    p = K(q)
    I = fractional_ideal(first(prime_decomposition(R,
                                           base_ring(R)(q)))[1])
    U = fractional_ideal(ideal(R, one(R)))
    V = Ref(:coordinate_space)
    M = Hecke.embedded_module(R, K, pseudo_matrix(R, K[1 a/p^2; 0 p], [I, U]);
                             overstructure = V)
    N = Hecke.embedded_module(R, K, K[1 1; 0 p^2]; overstructure = V)
    test_dual_bilinear_modules(M, N)
  end
end


# Bilinear discriminants include coefficient ideals and obey the index-square law.
@testset "Embedded-module discriminants" begin
  M = Hecke.embedded_module(ZZ, QQ, QQ[2 0; 1 3])
  G = QQ[0 1; 1 0]
  @test (@inferred discriminant(M, G)) == -36
  @test discriminant(2*M, G) == discriminant(M, G)*gen(Hecke.module_index(2*M, M))^2
  @test_throws ArgumentError discriminant(M, zero_matrix(QQ, 3, 3))
  @test_throws ArgumentError discriminant(M, identity_matrix(ZZ, 2))
  @test discriminant(M, zero_matrix(QQ, 2, 2)) == 0
  Z = Hecke.zero_embedded_module(ZZ, QQ, 2)
  @test discriminant(Z, G) == 1
  L = Hecke.embedded_module(ZZ, QQ, QQ[2 0])
  @test discriminant(L, identity_matrix(QQ, 2)) == 4
  L = Hecke.embedded_module(ZZ, QQ, QQ[1//2;;])
  @test_throws ArgumentError discriminant(L, identity_matrix(QQ, 1))

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(I))
  @test I^2 == fractional_ideal(ideal(R, 2))
  U = fractional_ideal(ideal(R, one(R)))
  M = Hecke.embedded_module(R, K, pseudo_matrix(R, K[1 0; 0 2], [I, U]))
  G = identity_matrix(K, 2)
  @test (@inferred discriminant(M, G)) == ideal(R, 8)
  @test discriminant(2*M, G) == discriminant(M, G)*Hecke.module_index(2*M, M)^2
  @test discriminant(M, zero_matrix(K, 2, 2)) == ideal(R, zero(R))
  Z = Hecke.zero_embedded_module(R, K, 0)
  @test discriminant(Z, zero_matrix(K, 0, 0)) == ideal(R, one(R))
  L = Hecke.embedded_module(R, K, K[1//2;;])
  @test_throws ArgumentError discriminant(L, identity_matrix(K, 1))
end
