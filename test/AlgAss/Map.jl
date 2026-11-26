@testset "AlgAss/Map" begin
  let
    k = GF(2)
    A = matrix_algebra(k, 2)
    B = matrix_ring(k, 2)
    f = hom(A, B, B.(matrix.(basis(A))))
    @test domain(f) === A
    @test codomain(f) === B
    @test is_one(f(one(A)))
    for _ in 1:10
      x = rand(A)
      y = rand(A)
      @test f(x * y) == f(x) * f(y)
      @test f(x + y) == f(x) + f(y)
    end

    @test_throws Hecke.AbstractAlgebra.NotImplementedError preimage(f, one(B))

    @test_throws ArgumentError hom(A, B, B.(matrix.(basis(A)))[1:3])
    @test_throws ArgumentError hom(A, B, [zero(B), zero(B), zero(B), zero(B)])

    g = hom(A, B, B.(matrix.(basis(A))); inverse = b -> A(matrix(b)))
    @test preimage(g, one(B)) == one(A)
  end

  let
    k = GF(2, 2)
    A = matrix_algebra(k, 2)
    B = matrix_ring(k, 2);
    f = hom(A, B, x -> x^2, B.(matrix.(basis(A))))
    @test f(gen(k) * one(A)) == gen(k)^2 * one(B)
  end

  # Test preimages under an inclusion, an isomorphism, and a quotient map.
  @testset "Element preimages of algebra morphisms" begin
    A = matrix_algebra(QQ, 2)
    Z, iota = center(A)
    @test preimage(iota, A(3)) == Z(3)
    outside = A(QQ[0 1; 0 0])
    @test !first(Hecke.has_preimage_with_preimage(iota, outside))
    @test_throws ArgumentError preimage(iota, outside)

    f = hom(A, A, basis(A))
    inv(f)
    @test preimage(f, A[2]) == A[2]

    _, t = polynomial_ring(QQ, "t")
    B = associative_algebra(t^2)
    Q, q = quo(B, radical(B))
    ok, b = Hecke.has_preimage_with_preimage(q, one(Q))
    @test ok && q(b) == one(Q)
  end

  @testset "Threaded morphisms" begin
    A = matrix_algebra(QQ, 1)
    f = Hecke.id_hom(A)

    @test length(f.c_t_threaded) >= Hecke._maxthreadid()
    @test length(f.d_t_threaded) >= Hecke._maxthreadid()

    results = Vector{Tuple{Bool, Bool}}(undef, Threads.nthreads())
    Threads.@threads :static for i in eachindex(results)
      results[i] = (f(one(A)) == one(A), preimage(f, one(A)) == one(A))
    end
    @test all(first, results)
    @test all(last, results)
  end
end

# Native field maps preserve parents and support the functional map interface.
@testset "Native algebra to field maps" begin
  _, x = polynomial_ring(QQ, "x")
  A = associative_algebra(x^2 - 2)
  D = Hecke.product_decomposition(Hecke.Field, A)
  p = Hecke.projection(D, 1)
  K = codomain(p)
  for a in basis(A)
    b = @inferred p(a)
    @test (@inferred preimage(p, b)) == a
    @test Hecke.image_fn(p)(a) == b
    @test Hecke.inverse_fn(p)(b) == a
  end
  B = associative_algebra(x^2 - 2)
  L, _ = quadratic_field(2)
  @test_throws ArgumentError p(one(B))
  @test_throws ArgumentError preimage(p, one(L))
  @test_throws ArgumentError p(1)
  @test_throws ArgumentError preimage(p, 1)
  @test parent(p(one(A))) === K
end

# Algebra-map preimages require unital injections and compatible ambients.
@testset "Algebra morphism preimages of embedded modules" begin
  K = QQ
  Kt, t = polynomial_ring(K, "t")
  A = associative_algebra(t^2)
  B = matrix_algebra(K, 2)
  e11 = B(K[1 0; 0 0])
  e12 = B(K[0 1; 0 0])
  f = hom(A, B, [one(B), e12])
  P = K[2 0 0 0; 0 3 0 0; 0 0 5 0; 0 0 0 7]
  M = Hecke.embedded_module(ZZ, K, P; overstructure = B)
  N = @inferred Hecke._preimage(f, M)
  expected = Hecke.embedded_module(ZZ, K, K[14 0; 0 5];
                                   overstructure = A)
  @test N == expected
  @test Hecke.ring(N) === ZZ && Hecke.overring(N) === K
  @test Hecke.overstructure(N) === A
  @test Hecke.ambient_rank(N) == dim(A)
  for x in (zero(A), one(A), 14*one(A), 5*basis(A)[2],
              14*one(A) + 5*basis(A)[2], inv(K(2))*basis(A)[2])
    @test (coefficients(x) in N) == (coefficients(f(x)) in M)
  end
  line = Hecke.embedded_module(ZZ, K, coordinates(B, [5*e12]);
                              overstructure = B)
  @test Hecke._preimage(f, line) ==
        Hecke.embedded_module(ZZ, K, K[0 5]; overstructure = A)
  Z = Hecke.embedded_module(ZZ, K, zero_matrix(K, 0, dim(B));
                           overstructure = B)
  @test iszero(rank(Hecke._preimage(f, Z)))
  @test Hecke._preimage(Hecke.id_hom(B), M) == M

  other = matrix_algebra(K, 2)
  @test_throws ArgumentError Hecke._preimage(f,
    Hecke.embedded_module(ZZ, K, P; overstructure = other))
  @test_throws ArgumentError Hecke._preimage(f,
    Hecke.embedded_module(ZZ, K, P))
  F, z = rational_function_field(K, "z")
  @test_throws ArgumentError Hecke._preimage(f,
    Hecke.embedded_module(parent(numerator(z)), F, identity_matrix(F, 4);
                          overstructure = B))
  BF = matrix_algebra(F, 2)
  base_change = hom(B, BF,
                    [BF(change_base_ring(F, matrix(b))) for b in basis(B)])
  @test_throws ArgumentError Hecke._preimage(base_change,
    Hecke.embedded_module(parent(numerator(z)), F, identity_matrix(F, 4);
                          overstructure = BF))
  @test_throws ArgumentError Hecke._preimage(f,
    Hecke.embedded_module(ZZ, K, identity_matrix(K, 5);
                          overstructure = B))
  no_matrix = Hecke.AbsAlgAssMor{typeof(A), typeof(B), QQMatrix}(A, B)
  @test_throws ArgumentError Hecke._preimage(no_matrix, M)
  wrong_matrix = hom(A, B, zero_matrix(K, 1, dim(B)); check = false)
  @test_throws ArgumentError Hecke._preimage(wrong_matrix, M)

  C = matrix_algebra(K, 1)
  unit = Hecke.embedded_module(ZZ, K, identity_matrix(K, dim(B));
                              overstructure = B)
  corner = hom(C, B, [e11])
  @test coefficients(corner(one(C))) in unit
  @test_throws ArgumentError Hecke._preimage(corner, unit)
  projection = hom(A, C, [one(C), zero(C)])
  @test projection(one(A)) == one(C)
  @test_throws ArgumentError Hecke._preimage(projection,
    Hecke.embedded_module(ZZ, K, K[1;;]; overstructure = C))
  nonunital = StructureConstantAlgebra(K, reshape(QQFieldElem[0], 1, 1, 1))
  @test_throws ArgumentError Hecke._preimage(hom(nonunital, B, [e12]), unit)
  D = zero_algebra(K)
  @test_throws ArgumentError Hecke._preimage(
    hom(D, B, zero_matrix(K, 0, dim(B))), unit)
  Z0 = Hecke.embedded_module(ZZ, K, zero_matrix(K, 0, 0);
                            overstructure = D)
  @test Hecke._preimage(Hecke.id_hom(D), Z0) == Z0
end
