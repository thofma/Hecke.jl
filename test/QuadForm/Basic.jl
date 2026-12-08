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
