@testset "generators and rank" begin
  M = Hecke.embedded_module(ZZ, QQ, QQ[1//2 0; 0 3; 3//2 0])

  @test rank(M) == 2
  @test basis_matrix(M) == QQ[1//2 0; 0 3]
  @test QQFieldElem[5//2, -6] in M
  @test !(QQFieldElem[1//4, 0] in M)

  N = Hecke.embedded_module(ZZ, QQ, QQ[2 0 0; 0 3 0])
  @test rank(N) == 2
  @test Hecke.ambient_rank(N) == 3
  @test !Hecke.has_full_rank(N)
  @test QQFieldElem[4, 6, 0] in N
  @test !(QQFieldElem[4, 6, 1] in N)
  @test !(QQFieldElem[1, 3, 0] in N)

  P = Hecke.embedded_module(ZZ, QQ, QQ[4 0 0; 0 6 0])
  @test issubset(P, N)
  @test module_index(P, N) == ideal(ZZ, 4)
  @test N + P == N
  @test intersect(N, P) == P
end

# Generator presentations and dimensions infer over all supported rings.
@testset "dimension inference" begin
  F, t = rational_function_field(GF(5), "t")
  K, _ = quadratic_field(-5)
  L, _ = function_field(polynomial(F, [-t^3 - t - 1, 0, 1]))
  rings = ((ZZ, QQ), (parent(numerator(t)), F),
           (localization(F, degree), F), (maximal_order(K), K),
           (maximal_order(Hecke.GenOrd(ZZ, K)), K),
           (finite_maximal_order(L), L), (infinite_maximal_order(L), L))
  for (R, K) in rings
    for (B, r) in ((identity_matrix(K, 2), 2),
                   (K[1 0 0; 2 0 0], 1),
                   (zero_matrix(K, 0, 3), 0),
                   (zero_matrix(K, 0, 0), 0))
      M = Hecke.embedded_module(R, K, B)
      G = @inferred Hecke.generator_matrix(M)
      @test nrows(G) == nrows(B)
      @test ncols(G) == ncols(B)
      @test (@inferred Hecke.ambient_rank(M)) == ncols(B)
      @test (@inferred rank(M)) == r
      @test (@inferred Hecke.has_full_rank(M)) == (r == ncols(B))
    end
  end
  for (R, K) in rings[1:3], cached in (false, true)
    V = view(identity_matrix(K, 3), 1:1, 1:3)
    M = Hecke.embedded_module(R, K, V; is_basis_matrix = cached)
    @test (@inferred Hecke.generator_matrix(M)) == V
    @test (@inferred Hecke.ambient_rank(M)) == 3
    @test (@inferred rank(M)) == 1
    @test !(@inferred Hecke.has_full_rank(M))
  end
end

# Generators span over the coefficient ring, including nonprincipal ideals.
@testset "coefficient ring generators" begin
  K, a = quadratic_field(-5)
  for R in (maximal_order(K), maximal_order(Hecke.GenOrd(ZZ, K)))
    I = K(1//3)*fractional_ideal(ideal(R, 2, R(1 + a)))
    U = fractional_ideal(ideal(R, one(R)))
    P = pseudo_matrix(R, K[1 0 0; 0 1 0], [I, U])
    M = Hecke.embedded_module(R, K, P; is_basis_matrix = true)
    @test (@inferred Hecke.generator_matrix(M)) === P
    b = gens(M)
    @test all(x -> parent(x) === M, b)
    B = matrix(K, length(b), 3, reduce(vcat, Hecke.ambient_coordinates.(b)))
    @test Hecke.embedded_module(R, K, B) == M
  end
end

@testset "basis" begin
  M = Hecke.embedded_module(ZZ, QQ, QQ[1//2 0 0; 0 3 0; 3//2 0 0])
  b = basis(M; copy = false)

  @test eltype(b) == elem_type(M)
  @test length(b) == rank(M) == 2
  @test all(x -> parent(x) === M, b)
  @test coordinates(b[1]) == ZZRingElem[1, 0]
  @test coordinates(b[2]) == ZZRingElem[0, 1]
  @test Hecke.ambient_coordinates(b[1]) == QQFieldElem[1//2, 0, 0]
  @test Hecke.ambient_coordinates(b[2]) == QQFieldElem[0, 3, 0]
  @test basis(M; copy = false) === b

  c = basis(M)
  @test c !== b
  @test c[1] !== b[1]
  @test all(x -> parent(x) === M, c)
  coordinates(c[1]; copy = false)[1] = ZZ(2)
  Hecke.ambient_coordinates(c[1])[1] = QQ(1)
  @test coordinates(b[1]) == ZZRingElem[1, 0]
  @test Hecke.ambient_coordinates(b[1]) == QQFieldElem[1//2, 0, 0]

  N = Hecke.embedded_module(ZZ, QQ, QQ[2 0; 0 3]; is_basis_matrix = true)
  d = basis(N)
  @test length(d) == 2
  @test coordinates(d[1]) == ZZRingElem[1, 0]
  @test Hecke.ambient_coordinates(d[1]) == QQFieldElem[2, 0]

  K, x = rational_function_field(QQ, "x")
  for (R, a) in ((parent(numerator(x)), x),
                 (localization(K, degree), inv(x)))
    N = Hecke.embedded_module(R, K, K[a 0; 0 1])
    d = basis(N)
    @test length(d) == 2
    @test all(y -> parent(y) === N, d)
    @test coordinates(d[1]) == elem_type(R)[one(R), zero(R)]
    @test coordinates(d[2]) == elem_type(R)[zero(R), one(R)]
    @test Hecke.ambient_coordinates(d[1]) == typeof(x)[a, K(0)]
    @test Hecke.ambient_coordinates(d[2]) == typeof(x)[K(0), K(1)]
  end

  Z = Hecke.zero_embedded_module(ZZ, QQ, 3)
  @test isempty(basis(Z))
  @test eltype(basis(Z)) == elem_type(Z)
  @test basis(Z; copy = false) === basis(Z; copy = false)
end

@testset "cached data and coordinates" begin
  B = QQ[2 0; 0 3]
  Binv = QQ[1//2 0; 0 1//3]
  M = Hecke.embedded_module(ZZ, QQ, B; is_basis_matrix = true, inverse = Binv)

  @test basis_matrix(M) === B
  @test basis_matrix_inverse(M) === Binv
  @test Hecke.basis_matrix_numerator(M) == ZZ[2 0; 0 3]
  @test Hecke.index_multiple(M) == 6

  fl, c = Hecke._in(QQFieldElem[2, 3], M, Val(true))
  @test fl
  @test c == ZZRingElem[1, 1]

  N = Hecke.embedded_module(ZZ, QQ, QQ[2 0; 0 3])
  fl, c = Hecke._in(QQFieldElem[1, 0], N, Val(true))
  @test !fl
  @test c == ZZRingElem[1, 0]

  P = Hecke.embedded_module(ZZ, QQ, QQ[2 0 0; 0 3 0])
  fl, c = Hecke._in(QQFieldElem[0, 0, 1], P, Val(true))
  @test !fl
  @test c == ZZRingElem[0, 0, 0]

  fl, C = Hecke._in(QQ[0 0 1], P, Val(true))
  @test !fl
  @test C == zero_matrix(ZZ, 1, 2)
  @test !Hecke._in(QQ[0 0 1], P)

  fl, C = Hecke._in(QQ[4 0; 0 6], M, Val(true))
  @test fl
  @test C == ZZ[2 0; 0 2]

  T = Hecke._tmp_mat_overring(M, 3)
  @test size(T) == (3, 2)
  @test size(Hecke._tmp_mat_overring(M, 2)) == (2, 2)

  H = Hecke.embedded_module(ZZ, QQ, QQ[4 0; 0 6; 8 0])
  H.index_multiple = ZZ(24)
  @test Hecke.basis_matrix_numerator(H) == ZZ[4 0; 0 6]
end

@testset "zero module" begin
  M = Hecke.zero_embedded_module(ZZ, QQ, 3)

  @test rank(M) == 0
  @test Hecke.ambient_rank(M) == 3
  @test !Hecke.has_full_rank(M)
  @test basis_matrix(M) == zero_matrix(QQ, 0, 3)
  @test QQFieldElem[0, 0, 0] in M
  @test !(QQFieldElem[0, 1, 0] in M)

  ambient = nothing
  Z = Hecke.embedded_module(ZZ, QQ, zero_matrix(QQ, 0, 2);
                            overstructure = ambient, is_basis_matrix = true)
  N = Hecke.embedded_module(ZZ, QQ, QQ[1 0]; overstructure = ambient)

  @test intersect(Z, N) == Z

  M1 = Hecke.embedded_module(ZZ, QQ, QQ[1 0]; overstructure = ambient)
  M2 = Hecke.embedded_module(ZZ, QQ, QQ[0 1]; overstructure = ambient)
  @test intersect(M1, M2) == Z
end

@testset "Dedekind domain matrix input" begin
  K, = quadratic_field(5)
  R = maximal_order(K)
  ambient = nothing
  M = Hecke.embedded_module(R, K, K[1//2 0; 0 3; 3//2 0];
                            overstructure = ambient)

  @test rank(M) == 2
  @test_throws ArgumentError basis_matrix(M)
  @test Hecke.is_known(basis_pmatrix, M)
  @test !Hecke.is_known(basis_matrix, M)
  @test !isdefined(M, :basis_matrix)
  @test (@inferred basis_pmatrix(M)) === basis_pmatrix(M)
  @test Hecke.overstructure(M) === ambient
  @test Hecke._in(K[5//2 -6], M)
  @test !Hecke._in(K[1//4 0], M)

  B = K[2 0; 0 3]
  Binv = inv(B)
  N = Hecke.embedded_module(R, K, B; overstructure = ambient,
                            is_basis_matrix = true, inverse = Binv)
  @test matrix(basis_pmatrix(N)) === B
  @test_throws ArgumentError basis_matrix(N)
  @test_throws ArgumentError basis_matrix_inverse(N)
  @test Hecke.overstructure(N) === ambient
  @test Hecke._in(K[2 3], N)
  @test !Hecke._in(K[1 0], N)

  P = Hecke.embedded_module(R, K, identity_matrix(R, 2);
                            is_basis_matrix = true)
  @test matrix(basis_pmatrix(P)) == identity_matrix(K, 2)
  @test Hecke._in(K[1 0], P)

  Z = Hecke.zero_embedded_module(R, K, 3)
  @test rank(Z) == 0
  @test Hecke.ambient_rank(Z) == 3
  @test base_ring(Hecke.generator_matrix(Z)) === R
  @test matrix(basis_pmatrix(Z)) == zero_matrix(K, 0, 3)
  @test_throws ArgumentError basis_matrix(Z)
end
