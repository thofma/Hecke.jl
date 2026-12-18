@testset "Basic" begin
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  OK = maximal_order(K)
  G = matrix(K, 5, 5, [ 1, 0, 0, 0, 0,
                        0, 1, 0, 0, 0,
                        0, 0, 7, 0, 0,
                        0, 0, 0, 1//2*(a + 1), 0,
                        0, 0, 0, 0, 1//2*(7*a + 35) ])

  V = quadratic_space(K, G)
  @test hasse_invariant(V, 2 * OK) == -1
  @test hasse_invariant(V, 7 * OK) == -1
  @test hasse_invariant(V, real_places(K)[1]) == 1
  @test hasse_invariant(V, real_places(K)[2]) == 1

  @test witt_invariant(V, 2 * OK) == -1
  @test witt_invariant(V, 7 * OK) == -1
  @test witt_invariant(V, real_places(K)[1]) == -1
  @test witt_invariant(V, real_places(K)[2]) == -1

  plc = real_places(K)
  _, _, d, H, I = @inferred invariants(V)
  @test d == 147//2*a+245//2
  @test H == Dict(2 * OK => -1, 7 * OK => -1)
  @test length(I) == 2 && (I[1][2], I[2][2]) in [(1, 0), (0, 1)]
  @test is_isometric(V, V)
  @test !is_isometric(V, quadratic_space(K, 5))

  W = quadratic_space(K, G[1:2,1:2])
  f = hom(W, V, K[1 0 0 0 0; 0 1 0 0 0], check=true)
  v = [K(1), K(0)]
  @test f(v) == image(f, v)
  g = hom(W, W, K[0 1; 1 0], check=true)
  h = compose(g, f)
  @test h(v) == f(g(v))
  @test Hecke.is_isotropic(V, real_places(K)[1])
end

@testset "Morphisms of spaces: accessors and errors" begin
  # hom with check, matrix of a morphism, image of a lattice
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  V = quadratic_space(K, K[1 0; 0 a + 3])
  W = quadratic_space(K, K[1;;])
  @test_throws ErrorException hom(W, V, K[0 1], check = true)
  f = hom(W, V, K[1 0], check = true)
  @test matrix(f) == K[1 0]
  L = lattice(W)
  @test f(L) == lattice(V, K[1 0])
  g = hom(V, W, K[1; 0], check = false)
  @test_throws ErrorException g(lattice(V))
end

@testset "Morphisms of spaces: equality and hashing" begin
  # equal if domain, codomain and matrix agree
  K, a = quadratic_field(5)
  V = quadratic_space(K, K[1 0; 0 a + 3])
  W = quadratic_space(K, K[1;;])
  W2 = quadratic_space(K, K[1;;]; cached = false)
  f = hom(W, V, K[1 0])
  @test f == hom(W, V, K[1 0])
  @test hash(f) == hash(hom(W, V, K[1 0]))
  @test f != hom(W, V, K[0 1])
  @test f != hom(W2, V, K[1 0])
  @test hom(V, W, K[1; 0]) != hom(V, W2, K[1; 0])
  @test length(unique([f, hom(W, V, K[1 0]), hom(W, V, K[0 1])])) == 2
  @test haskey(Dict(f => 1), hom(W, V, K[1 0]))
  @test_throws ArgumentError hom(W, V, QQ[1 0])
  @test_throws ArgumentError hom(W, V, ZZ[1 0])
  E, b = cyclotomic_field_as_cm_extension(3)
  H = hermitian_space(E, 2)
  h = hom(H, H, E[0 1; 1 0])
  @test h == hom(H, H, E[0 1; 1 0]) && h != hom(H, H, E[1 0; 0 1])
  @test compose(h, h) == hom(H, H, identity_matrix(E, 2))
  @test hash(compose(h, h)) == hash(hom(H, H, identity_matrix(E, 2)))
  V1, inj, proj = biproduct(V, W)
  @test compose(inj[1], proj[1]) == hom(V, V, identity_matrix(K, 2))
  @test compose(inj[1], proj[2]) == hom(V, W, zero_matrix(K, 2, 1))
end

@testset "Isotropy at infinite places" begin
  # degenerate, rank one, complex and indefinite cases at the infinite places
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  p = real_places(K)[1]
  @test is_isotropic(quadratic_space(K, K[1 0; 0 0]), p)
  @test !is_isotropic(quadratic_space(K, K[1;;]), p)
  @test !is_isotropic(quadratic_space(K, K[1 0; 0 a + 3]), p)
  @test is_isotropic(quadratic_space(K, K[1 0; 0 a - 3]), p)

  K3, c = number_field(x^3 - 2, "c")
  V = quadratic_space(K3, K3[1 0; 0 1])
  @test !is_isotropic(V, real_places(K3)[1])
  @test is_isotropic(V, complex_places(K3)[1])

  @test !is_isotropic(quadratic_space(QQ, QQ[1 0; 0 1]), inf)
  @test is_isotropic(quadratic_space(QQ, QQ[1 0; 0 -1]), inf)
  @test is_isotropic(quadratic_space(QQ, QQ[1 0; 0 0]), inf)
  @test !is_isotropic(quadratic_space(QQ, QQ[-1;;]), inf)
end

@testset "Local norms in quadratic extensions" begin
  # is_local_norm agrees with the Hilbert symbol (a, disc)_p; normic defect
  Qx, x = polynomial_ring(QQ, "x")
  F, s = number_field(x^2 + 1, "s")
  OF = maximal_order(F)
  for p in [2, 3, 5, 7], a in [-1, 2, 3, 5, 7]
    fl = hilbert_symbol(a, -1, p) == 1
    @test is_local_norm(F, a, p) == fl
    @test is_local_norm(F, ZZ(a), ZZ(p)) == fl
    @test is_local_norm(F, QQ(a), ZZ(p)) == fl
    P = prime_decomposition(OF, p)[1][1]
    @test is_local_norm(F, QQ(a), P) == fl
    @test is_local_norm(F, a, P) == fl
  end
  @test all(p -> is_local_norm(F, norm(3 * s + 4), p), [2, 3, 5, 7])
  K3, _ = number_field(x^3 - 2, "c")
  @test_throws ErrorException is_local_norm(K3, 5, 3)

  K, a = number_field(x^2 - 5, "a")
  OK = maximal_order(K)
  Kt, t = polynomial_ring(K, "t")
  E, b = number_field(t^2 + 1, "b")
  OE = maximal_order(E)
  @test_throws ErrorException is_local_norm(E, a, 3 * OF)
  p2 = prime_decomposition(OK, 2)[1][1]
  p5 = prime_decomposition(OK, 5)[1][1]
  for p in [p2, p5], u in [K(1), K(-1), a, K(2), (1 + a)//2, norm(b + a)]
    fl = hilbert_symbol(u, K(-1), p) == 1
    @test is_local_norm(E, u, p) == fl
    if fl
      @test normic_defect(E, u, p) == inf
    else
      d = valuation(discriminant(OE), p)
      @test normic_defect(E, u, p) == valuation(u, p) + d - 1
    end
  end
  @test !is_local_norm(E, a, p2)
  @test normic_defect(E, a, p2) == 1
  @test normic_defect(E, zero(K), p2) == inf
  @test is_local_norm(E, norm(b + a), p2)

  @test uniformizer(ZZ(3)) == 3
end

@testset "Maps of change of scalars" begin
  # printing, images and preimages of the map returned by restrict_scalars
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  V = quadratic_space(K, K[1 0; 0 a + 3])
  Vres, res = restrict_scalars(V, QQ)
  @test sprint(show, MIME"text/plain"(), res) ==
        "Map of change of scalars\n" *
        "  from quadratic space of dimension 4\n" *
        "  to quadratic space of dimension 2"
  @test sprint(show, res) ==
        "Map of change of scalars between hermitian spaces"
  @test sprint(show, res; context = :supercompact => true) ==
        "Map of change of scalars"

  v = QQFieldElem[1, 2, 3, 4]
  w = res(v)
  B = absolute_basis(K)
  @test w == [v[1] * B[1] + v[2] * B[2], v[3] * B[1] + v[4] * B[2]]
  @test res(matrix(QQ, 1, 4, v)) == w
  @test res(matrix(QQ, 4, 1, v)) == w
  @test res \ w == v
  @test res \ [1, 2] == res \ [K(1), K(2)]
  @test res(res \ [1, 2]) == [K(1), K(2)]
  @test inner_product(Vres, v, v) == tr(inner_product(V, w, w))
  @test_throws ArgumentError res(matrix(QQ, 2, 2, v))
  @test_throws ArgumentError res(v[1:3])
  @test_throws ArgumentError res \ [K(1)]
end

@testset "Images of ideals under automorphisms" begin
  # complex conjugation of a non-simple relative field swaps the two primes
  # above a split prime
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  OK = maximal_order(K)
  Kt, t = polynomial_ring(K, "t")
  E, g = number_field([t^2 + 1], "g")
  OE = maximal_order(E)
  p = prime_decomposition(OK, 41)[1][1]
  P = [q[1] for q in prime_decomposition(OE, p)]
  @test length(P) == 2
  f = hom(E, E, [-g[1]])
  @test image(f, P[1]) == P[2] && image(f, P[2]) == P[1]
  @test image(id_hom(E), P[1]) == P[1]
  I = P[1]^2 * P[2]
  @test minimum(I) == p^2 && norm(I) == p^3
  J = image(f, I)
  @test J == P[2]^2 * P[1] && J != I
  @test norm(J) == norm(I) && minimum(J) == minimum(I)
  @test image(f, J) == I
  # an inert prime (over 11, split in K) and a ramified prime (over 2) are
  # fixed by the conjugation
  for q in [11, 2]
    p = prime_decomposition(OK, q)[1][1]
    lP = prime_decomposition(OE, p)
    @test length(lP) == 1
    P, e = lP[1]
    @test e == (q == 2 ? 2 : 1)
    @test image(f, P) == P
  end
end
