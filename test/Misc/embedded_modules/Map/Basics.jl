# Map interfaces include inverse images of submodules and residue subspaces.
# Residue subspace pullbacks preserve membership and the ambient embedding.
@testset "Residue subspace preimages" begin
  function test_residue_subspace_preimages(M, p)
    V, q = Hecke.quotient_vector_space(M, p)
    F = base_ring(V)
    b = preimage(q, V([F(1), F(1)]))
    N = kernel(q) + Hecke.embedded_module(Hecke.ring(M), Hecke.overring(M),
          matrix(Hecke.overring(M), 1, Hecke.ambient_rank(M),
                 Hecke.ambient_coordinates(b));
          overstructure = Hecke.overstructure(M))
    W, g = Hecke.quotient_vector_space(M, N, p)
    for f in (q, g)
      D = codomain(f)
      F = base_ring(D)
      d = dim(D)
      matrices = (zero_matrix(F, 0, d), identity_matrix(F, d),
                  matrix(F, 2, d, [F(i) for i in 1:2*d]))
      for C in matrices
        H = @inferred preimage(f, C)
        @test issubset(kernel(f), H) && issubset(H, M)
        @test Hecke.ring(H) === Hecke.ring(M)
        @test Hecke.overring(H) === Hecke.overring(M)
        @test Hecke.overstructure(H) === Hecke.overstructure(M)
        @test Hecke.ambient_rank(H) == Hecke.ambient_rank(M)
        Q, = Hecke.quotient_vector_space(M, H, p)
        @test dim(Q) == d - rank(C)
        for a in 0:3, c in 0:3
          x = preimage(f, D([F(a + i*c) for i in 1:d]))
          v = matrix(F, 1, d, coordinates(f(x)))
          @test (Hecke.ambient_coordinates(x) in H) ==
                (rank(vcat(C, v)) == rank(C))
        end
      end
      @test preimage(f, zero_matrix(F, 0, d)) == kernel(f)
      @test preimage(f, identity_matrix(F, d)) == M
      @test_throws ArgumentError preimage(f, zero_matrix(F, 1, d + 1))
      @test_throws ArgumentError preimage(f, zero_matrix(QQ, 1, d))
    end
    Z, z = Hecke.quotient_vector_space(M, M, p)
    @test preimage(z, zero_matrix(base_ring(Z), 0, 0)) == M
  end

  Kfun, t = rational_function_field(GF(3), :t; cached = false)
  for (R, K, p) in ((ZZ, QQ, 3),
                    (parent(numerator(t)), Kfun, numerator(t^2 + 1)),
                    (localization(Kfun, degree), Kfun,
                     localization(Kfun, degree)(inv(t))))
    M = Hecke.embedded_module(R, K, K[1//2 0 0; 0 1 0];
                              overstructure = :residue_test)
    test_residue_subspace_preimages(M, p)
  end
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  C = fractional_ideal(ideal(R, 2, R(1 + a)))
  M = Hecke.embedded_module(R, K,
        pseudo_matrix(R, K[1//6 0 0; a 3 0], [C, inv(C)]);
        overstructure = :residue_test)
  test_residue_subspace_preimages(M, first(prime_decomposition(R, 2))[1])
end

@testset "map interface and printing" begin
  M = Hecke.embedded_module(ZZ, QQ, QQ[2 0; 0 3])
  N = Hecke.embedded_module(ZZ, QQ, QQ[1 0; 0 1])
  f = (@inferred hom(M, N, basis(N)))

  @test f isa Hecke.EmbeddedModuleMap
  @test (@inferred domain(f)) === M
  @test (@inferred codomain(f)) === N
  @test f(basis(M)[1]) == basis(N)[1]
  @test image(f, basis(M)[2]) == basis(N)[2]
  @test preimage(f, basis(N)[1]) == basis(M)[1]

  text = sprint(show, MIME"text/plain"(), f)
  @test occursin("Homomorphism of embedded modules", text)
  @test occursin("from embedded module of rank 2", text)
  @test occursin("to embedded module of rank 2", text)
  @test occursin("defined by", text)
  @test occursin(" -> ", text)
  @test startswith(sprint(show, f), "Map: ")
  @test (@inferred show(IOBuffer(), MIME"text/plain"(), f)) === nothing
  @test (@inferred show(IOBuffer(), f)) === nothing

  g = hom(M, ZZ, ZZRingElem[2, 3])
  x = Hecke._element_from_coordinates(M, ZZRingElem[4, -1])
  @test codomain(g) === ZZ
  @test (@inferred g(x)) == 5
  @test occursin("to integer ring", sprint(show, MIME"text/plain"(), g))
  @test_throws ErrorException preimage(g, ZZ(1))

  @test_throws ArgumentError hom(M, N, basis(N)[1:1])
  @test_throws ArgumentError hom(M, N, basis(M))
  @test_throws ArgumentError f(basis(N)[1])
  @test_throws ArgumentError preimage(f, basis(M)[1])

  h = hom(M, QQ, QQFieldElem[2, 3])
  @test codomain(h) === QQ
  @test h(x) == QQ(5)
  @test occursin("to rational field", sprint(show, MIME"text/plain"(), h))

  K, t = rational_function_field(QQ, "t")
  P = Hecke.embedded_module(parent(numerator(t)), K, identity_matrix(K, 2))
  @test_throws ArgumentError hom(M, P, basis(P))
end

@testset "Submodule preimages over PIDs" begin
  F, t = rational_function_field(GF(7), "t")
  for (R, K, c) in ((ZZ, QQ, QQ(2)), (parent(numerator(t)), F, t),
                    (localization(F, degree), F, inv(t)))
    M = Hecke.embedded_module(R, K, identity_matrix(K, 2))
    N = Hecke.embedded_module(R, K, K[1;;])
    f = Hecke._hom_from_ambient_matrix(M, N, K[1; 0;;])
    P = Hecke.embedded_module(R, K, K[c;;])
    expected = Hecke.embedded_module(R, K, K[c 0; 0 1])
    @test (@inferred preimage(f, P)) == expected
    @test preimage(f, N) == M
    @test preimage(f, Hecke.zero_embedded_module(R, K, 1)) == kernel(f)
    @test_throws ArgumentError preimage(f, M)
    @test_throws ArgumentError preimage(f,
      Hecke.embedded_module(R, K, K[inv(c);;]))
  end
end
