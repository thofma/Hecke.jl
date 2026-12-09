@testset "Genus" begin
  Qx, x = QQ["x"]
  K, a = number_field(x - 1, "a", cached = false)
  OK = maximal_order(K)
  rlp = real_places(K)
  sig = Dict(rlp[1] => 2)

  p2 = prime_decomposition(OK, 2)[1][1]
  p3 = prime_decomposition(OK, 3)[1][1]
  p5 = prime_decomposition(OK, 5)[1][1]

  @test length(Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 0)) == 8
  @test length(Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 1)) == 8
  @test length(Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 2)) == 16
  @test length(Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 3)) == 24
  @test length(Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 4)) == 32

  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 0)) == 2
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 1)) == 4
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 2)) == 8
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 3)) == 16
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 4)) == 28
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 5)) == 46
  @test length(Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 6)) == 72

  @test length(Hecke.quadratic_local_genera(K, p5, rank = 4, det_val = 2)) == 8
  @test length(Hecke.quadratic_local_genera(K, p5, rank = 4, det_val = 1)) == 4
  @test length(Hecke.quadratic_local_genera(K, p5, rank = 2, det_val = 0)) == 2
  @test length(Hecke.quadratic_local_genera(K, p5, rank = 2, det_val = 1)) == 4

  @test length(Hecke.quadratic_genera(K, rank = 2, signatures = sig, det = 5^2 * 8 * 9 * OK)) == 27
  @test length(Hecke.quadratic_genera(K, rank = 2, signatures = sig, det = 5 * 7 * 8 * 9 * OK)) == 36
  @test length(Hecke.quadratic_genera(K, rank = 2, signatures = sig, det = 2^5 * OK)) == 5
  @test length(Hecke.quadratic_genera(K, rank = 2, signatures = sig, det = 11 * 13^2 * OK)) == 6

  G1 = Hecke.quadratic_local_genera(K, p3, rank = 3, det_val = 1)[4]
  G1a = Hecke.quadratic_local_genera(K, p3, rank = 3, det_val = 1)[4]
  G1a.uniformizer = 4*G1.uniformizer
  @test G1 == G1a
  @test G1+G1a == G1+G1
  G2 = Hecke.quadratic_local_genera(K, p3, rank = 3, det_val = 1)[4]
  G2.uniformizer = -G2.uniformizer
  @test G2 != G1
  @test G2 != G1a

  # test representative and direct_sum

  G = Hecke.quadratic_local_genera(K, p2, rank = 3, det_val = 4)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    @test L1 in G1
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test G3 == genus(L3, p2)
    @test genus(L1,p2) + genus(QuadLat,p2) == G1
  end
  @test sprint(show, G[1]) isa String
  @test sprint(show, "text/plain", G[1]) isa String

  G = Hecke.quadratic_local_genera(K, p2, rank = 3, det_val = 1)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test G3 == genus(L3, p2)
  end

  G = Hecke.quadratic_local_genera(K, p2, rank = 5, det_val = 1)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    @test L1 in G1
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test G3 == genus(L3, p2)
  end

  G = Hecke.quadratic_local_genera(K, p3, rank = 5, det_val = 5)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test G3 == genus(L3, p3)
    @test genus(L1,p3) + genus(QuadLat,p3) == G1
  end
  q = genus(QuadLat,p2)
  @test det(q) == 1
  @test rank(q) == 0
  @test hasse_invariant(q) == 1

  @test sprint(show, G[1]) isa String
  @test sprint(show, "text/plain", G[1]) isa String

  G = Hecke.quadratic_local_genera(K, p5, rank = 2, det_val = 1)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test G3 == genus(L3, p5)
  end

  G = Hecke.quadratic_genera(K, rank = 3, signatures = sig, det = 2 * 9 * OK)
  for i in 1:10
    G1 = rand(G)
    G2 = rand(G)
    L1 = representative(G1)
    L2 = representative(G2)
    G3 = @inferred direct_sum(G1, G2)
    L3, = direct_sum(L1, L2)
    @test L3 in G3
  end

  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x - 1;
  K, a = number_field(f)
  D = matrix(K, 3, 3, [30, -15, 0, -15, 30, -15, 0, -15, 30]);
  gens = [[1, 0, 0], [1, 0, 0], [0, 1, 0], [0, 1, 0], [5//6, 2//3, 1//6], [5//6, 2//3, 1//6]]
  L = quadratic_lattice(K, gens, gram = D)
  p = prime_decomposition(maximal_order(K), 5)[1][1]
  fl, LL = Hecke.is_maximal_integral(L, p)
  @test !fl

  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x^2 - 2;
  K, a = number_field(f)
  p = prime_ideals_over(maximal_order(K),2)[1]
  D = matrix(K, 3, 3, [1//64, 0, 0, 0, 1//64, 0, 0, 0, 1//64]);
  gens = [[64, 0, 0], [248*a + 88, 0, 0], [32, 32, 0], [100*a + 136, 100*a + 136, 0], [32, 0, 32], [20*a + 136, 0, 20*a + 136]]
  L = quadratic_lattice(K, gens, gram = D)
  @test sprint(show, Hecke.JorDec(L, p)) isa String
  @test sprint(show,"text/plain" , Hecke.JorDec(L, p)) isa String
  @test sprint(show, genus(L, p)) isa String
  @test sprint(show, "text/plain", genus(L, p)) isa String

  R, x = polynomial_ring(QQ,:x)
  F,a = number_field(x^2-2,:a)
  OF = maximal_order(F)
  pl = real_places(F)
  p = prime_ideals_over(OF, 2)[1]
  p3 = prime_ideals_over(OF, 3)[1]

  # Test the computation of jordan decomposition
  G = Hecke.quadratic_local_genera(F, p, rank = 3, det_val = 2)
  for g in G
    g1 = genus(QuadLat, p, g.ranks, g.scales, g.weights, g.dets, g.normgens, g.witt)
    representative(g1) in G  # computes jordan decompositions
  end
  G = Hecke.quadratic_local_genera(F, p3, rank = 3, det_val = 2)
  for g in G
    g1 = genus(QuadLat, p3, g.uniformizer, g.ranks, g.scales, g.detclasses)
    representative(g1) in G  # computes jordan decompositions
  end

  sig = Dict([(pl[1],0),(pl[2],0)])
  for d in 1:(long_test ? 10 : 3)
    for G in Hecke.quadratic_genera(F,rank=2,det=d*OF,signatures=sig)
      @test representative(G) in G
    end
  end
  sig = Dict([(pl[1],3),(pl[2],2)])
  for d in 1:(long_test ? 10 : 3)
    for G in Hecke.quadratic_genera(F,rank=4,det=d*OF,signatures=sig)
      @test representative(G) in G
    end
  end

  R, x = polynomial_ring(QQ,:x)
  F,a = number_field(x^3+x+1,:a)
  OF = maximal_order(F)
  pl = real_places(F)
  sig = Dict([(pl[1],0)])
  for d in 1:(long_test ? 10 : 3)
    for G in Hecke.quadratic_genera(F,rank=2,det=d*OF,signatures=sig)
      @test representative(G) in G
    end
  end
  sig = Dict([(pl[1],3)])
  for d in 1:(long_test ? 10 : 3)
    for G in Hecke.quadratic_genera(F,rank=3,det=d*OF,signatures=sig)
      @test representative(G) in G
    end
  end
end

@testset "Hashes" begin
  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x - 1;
  K, a = number_field(f, "a", cached = false)
  D = matrix(K, 3, 3, [4, 0, 0, 0, 10, 0, 0, 0, 20]);
  gens = Vector{AbsSimpleNumFieldElem}[map(K, [0, 1, 0]), map(K, [0, 1, 0]), map(K, [-5//4, 3//2, 3//4]), map(K, [-5//4, 3//2, 3//4]), map(K, [-5//4, -1//2, -1//4]), map(K, [-5//4, -1//2, -1//4])]
  L = quadratic_lattice(K, gens, gram = D)
  L2 = lattice(ambient_space(L), pseudo_matrix(L))
  p1 = support(5*maximal_order(K))[1]
  p2 = support(2*maximal_order(K))[1]
  @test length(unique!([genus(L), genus(L2)])) == 1
  @test length(unique!([genus(L, p1), genus(L, p1)])) == 1
  @test length(unique!([genus(L, p2), genus(L, p2)])) == 1

  L = lattice(quadratic_space(QQ, 0))
  G = genus(L)
  @test length(unique([G, G, G])) == 1
end


@testset "representative at a prime above 2^63" begin
  p = next_prime(ZZ(2)^63)
  while p % 4 != 3
    p = next_prime(p)
  end
  # II_(0,4) p^2: two copies of the even binary form of determinant p
  B = ZZ[2 1; 1 divexact(p + 1, 2)]
  L = integer_lattice(gram = -block_diagonal_matrix([B, B]))
  G = genus(L)
  # the symbol alone, with no representative attached to it
  G2 = genus(discriminant_group(L), (0, 4))
  @test genus(representative(G2)) == G
end

@testset "direct sum of global genera" begin
  # the local symbols of the summands store equal but non-identical primes
  Qx, x = QQ["x"]
  K, a = number_field(x^2 - 2, "a", cached = false)
  Ls = [quadratic_lattice(K, gram = diagonal_matrix(K, [K(3), K(1)])),
        quadratic_lattice(K, gram = identity_matrix(K, 2)),
        quadratic_lattice(K, gram = diagonal_matrix(K, [K(5), K(-1), a])),
        quadratic_lattice(K, gram = diagonal_matrix(K, [a, 2*a + 1]))]
  for L1 in Ls, L2 in Ls
    G = @inferred direct_sum(genus(L1), genus(L2))
    @test G == genus(direct_sum(L1, L2)[1])
    @test G.rank == rank(L1) + rank(L2)
  end
end

@testset "local genera: printing" begin
  # show methods of local genera and of their Jordan decompositions
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 2, "a")
  OK = maximal_order(K)
  p2 = prime_decomposition(OK, 2)[1][1]
  p3 = prime_decomposition(OK, 3)[1][1]
  L = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 1, 3])))

  g3 = genus(L, p3)
  s = sprint(show, MIME"text/plain"(), g3)
  @test startswith(s, "Local genus symbol for quadratic lattices\n")
  @test occursin("Prime ideal: <3>\nUnifomizer: 3\n", s)
  @test endswith(s, "Jordan blocks (scale, rank, determinant class):\n" *
                    "  (0, 2, 1)\n  (1, 1, 1)")
  @test sprint(show, g3) ==
        "Local genus symbol for quadratic lattices over the 3-adic integers"
  @test sprint(show, g3; context = :supercompact => true) ==
        "(0, 2, 1)(1, 1, 1)"
  J3 = jordan_decomposition(g3)
  s = sprint(show, MIME"text/plain"(), J3)
  @test startswith(s, "Jordan decomposition for quadratic lattices\n")
  @test endswith(s, "Prime ideal: <3>\n" *
                    "Jordan blocks (scale, rank, determinant class):\n" *
                    "  (0, 2, 1)\n  (1, 1, 3)")
  @test sprint(show, J3) ==
        "Jordan decomposition for quadratic lattices over the 3-adic integers"
  @test sprint(show, J3; context = :supercompact => true) ==
        "<3>: (0, 2, 1)(1, 1, 3)"

  g2 = genus(L, p2)
  s = sprint(show, MIME"text/plain"(), g2)
  @test endswith(s, "Prime ideal: <2, a>\nJordan block " *
                    "(scale, rank, norm generator, weight, det, Witt):\n" *
                    "  (0, 3, 1, 2, 3, 1)")
  @test sprint(show, g2; context = :supercompact => true) ==
        "(0, 3, 1, 2, 3, 1)"
  J2 = jordan_decomposition(g2)
  s = sprint(show, MIME"text/plain"(), J2)
  @test endswith(s, "Prime ideal: <2, a>\nJordan block " *
                    "(scale, rank, norm generator, weight, det, Witt):\n" *
                    "  (0, 3, 1, 2, 3, 1)")
  @test sprint(show, J2; context = :supercompact => true) ==
        "<2, a>: (0, 3, 1, 2, 3, 1)"

  # rank zero
  for p in [p2, p3]
    g0 = genus(QuadLat, p)
    @test endswith(sprint(show, MIME"text/plain"(), g0), "):")
    @test sprint(show, g0; context = :supercompact => true) ==
          "Empty local quadratic genus"
    J0 = jordan_decomposition(g0)
    @test endswith(sprint(show, MIME"text/plain"(), J0), "):")
    @test sprint(show, J0; context = :supercompact => true) ==
          "Empty Jordan decomposition"
    @test rank(g0) == 0
    @test isone(det(g0))
    @test hasse_invariant(g0) == 1
    @test rank(representative(g0)) == 0
    @test hash(g0) == hash(genus(QuadLat, p))
    @test g0 == genus(quadratic_lattice(K, gram = zero_matrix(K, 0, 0)), p)
  end
  @test witt_invariant(genus(QuadLat, p2)) == 1
end

@testset "local genera: invariants and equality" begin
  # invariants of non-dyadic genera agree with those of a representative
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 2, "a")
  OK = maximal_order(K)
  p2 = prime_decomposition(OK, 2)[1][1]
  p3 = prime_decomposition(OK, 3)[1][1]
  p7, q7 = [P for (P, _) in prime_decomposition(OK, 7)]
  L = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 7, 3])))
  V = rational_span(L)
  for p in [p2, p3, p7, q7]
    g = genus(L, p)
    @test hasse_invariant(g) == hasse_invariant(V, p)
    @test is_local_square(det(g) * det(V), p)
    @test rank(g) == 3
    @test is_dyadic(g) == (p == p2)
    @test L in g
    @test representative(g) in g
  end
  @test dets(genus(L, p3)) == [1, 1]
  @test scales(genus(L, p7)) == [0, 1]
  @test ranks(genus(L, p7)) == [2, 1]
  @test_throws ArgumentError uniformizer(genus(L, p2))
  @test_throws ArgumentError norms(genus(L, p3))
  @test norms(genus(L, p2)) == [0]

  # genera at different primes or of different rank are different
  @test genus(L, p7) != genus(L, q7)
  @test genus(L, p2) != genus(L, p3)
  M = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 21])))
  @test genus(L, p2) != genus(M, p2)
  @test genus(L, p3) != genus(M, p3)

  # the representative and the global genus of a lattice with odd bad primes
  G = genus(L)
  @test representative(G) in G
  @test L in G
  @test !(M in G)
end

@testset "non-dyadic local genera from invariants" begin
  # over QQ at 5, where -1 is a square, and with different uniformizers
  K, _ = rationals_as_number_field()
  OK = maximal_order(K)
  p5 = prime_decomposition(OK, 5)[1][1]
  M = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 10])))
  g = genus(QuadLat, p5, K(5), [1, 1], [0, 1], [1, -1])
  @test g == genus(M, p5)
  @test dets(g) == [1, -1]
  @test valuation(det(g), p5) == 1
  @test is_local_square(det(g) * 10, p5)
  @test hasse_invariant(g) == hasse_invariant(rational_span(M), p5)
  @test representative(g) in g
  # 2 is not a square at 5, so replacing the uniformizer 5 by 10 changes the
  # determinant classes of the blocks of odd rank times scale
  h = genus(QuadLat, p5, K(10), [1, 1], [0, 1], [1, 1])
  @test h == g
  @test genus(QuadLat, p5, K(10), [1, 1], [0, 1], [1, -1]) != g
  g1 = genus(QuadLat, p5, K(5), [1, 2], [1, 2], [1, -1])
  s = direct_sum(g, g1)
  @test s == direct_sum(h, g1)
  @test s == direct_sum(g1, h)
  @test s == g + g1
  @test s == genus(direct_sum(representative(h), representative(g1))[1], p5)
  @test ranks(s) == [1, 2, 2]
  @test scales(s) == [0, 1, 2]
  @test_throws ArgumentError direct_sum(g, genus(QuadLat,
                                    prime_decomposition(OK, 3)[1][1]))
  @test_throws ArgumentError genus(QuadLat, prime_decomposition(OK, 2)[1][1],
                                   K(2), [1], [0], [1])
end

@testset "representatives of dyadic unimodular genera" begin
  # unimodular blocks of rank 5 to 8 are reconstructed from their invariants
  Qx, x = polynomial_ring(QQ, "x")
  for (K, a) in [rationals_as_number_field(), number_field(x^2 - 2, "a")]
    p2 = prime_decomposition(maximal_order(K), 2)[1][1]
    for n in 5:8, u in [1, 3, 5, -1], v in [1, 3]
      D = K.(vcat(ones(Int, n - 2), [v, u]))
      L = quadratic_lattice(K, gram = diagonal_matrix(D))
      g = genus(L, p2)
      R = representative(g)
      @test rank(R) == n
      @test genus(R, p2) == g
      @test is_locally_isometric(R, L, p2)
    end
  end
end

@testset "global genera: printing, equality and sums" begin
  # show, == and + of genera of quadratic lattices
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 2, "a")
  K1, _ = rationals_as_number_field()
  lat(F, D) = quadratic_lattice(F, gram = diagonal_matrix(F.(D)))
  L = lat(K, [1, 1, 3])
  G = genus(L)
  s = sprint(show, MIME"text/plain"(), G)
  @test startswith(s, "Genus symbol for quadratic lattices\n")
  @test occursin("Signatures: \n", s)
  @test occursin("Local symbols: \n", s)
  @test occursin("<2, a> => (0, 3, 1, 2, 3, 1)", s)
  @test occursin("<3> => (0, 2, 1)(1, 1, 1)", s)
  @test occursin("Genus symbol for quadratic lattices of rank 3 over",
                 sprint(show, G))
  @test sprint(show, G; context = :supercompact => true) ==
        "Genus symbol for quadratic lattices"
  G1 = genus(lat(K1, [1, 1, 2]))
  s = sprint(show, MIME"text/plain"(), G1)
  @test occursin("Signature: \n", s)
  @test occursin("Local symbol: \n", s)

  @test length(primes(G)) == 2
  @test all(==(0), values(signatures(G)))
  @test G != genus(lat(K1, [1, 1, 3]))
  @test G != genus(lat(K, [1, 1, 15]))
  @test G != genus(lat(K, [1, 1, 5]))
  # 11/3 is a square at the prime above 2, so only the odd primes differ
  @test G != genus(lat(K, [1, 1, 11]))
  @test G != genus(lat(K, [1, 1, -3]))
  @test G == genus(lat(K, [1, 3 * (1 + a)^2, 1]))
  M = lat(K, [1, 5])
  @test G + genus(M) == genus(direct_sum(L, M)[1])
  @test direct_sum(G, genus(M)) == G + genus(M)
  S = G + G
  @test representative(S) in S
end

@testset "quadratic genera of given rank and determinant" begin
  # the genera over QQ are those of integer lattices; rank one genera exist
  # (regression)
  K, _ = rationals_as_number_field()
  OK = maximal_order(K)
  pl = real_places(K)[1]
  for (r, neg, d) in [(1, 0, 1), (1, 0, 3), (1, 1, 6), (2, 0, 1), (2, 0, 3),
                      (2, 1, 4), (2, 0, 12), (3, 0, 2), (3, 1, 4)]
    G = Hecke.quadratic_genera(K; rank = r, signatures = Dict(pl => neg),
                               det = d * OK)
    @test length(G) == length(integer_genera((r - neg, neg), (-1)^neg * d))
    for g in G
      L = representative(g)
      @test L in g
      @test rank(L) == r
      @test volume(L) == d * OK
      @test signature_tuple(rational_span(L), pl)[3] == neg
    end
  end
  # a field of class number two without real places
  F, a = number_field(polynomial_ring(QQ, "x")[2]^2 + 5, "a")
  OF = maximal_order(F)
  sig = Dict{InfPlc{AbsSimpleNumField, AbsSimpleNumFieldEmbedding}, Int}()
  G = Hecke.quadratic_genera(F; rank = 2, signatures = sig, det = 2 * OF)
  @test !isempty(G)
  @test all(g -> representative(g) in g, G)
  @test all(g -> volume(representative(g)) == 2 * OF, G)
end

@testset "dets and equality of dyadic local genera" begin
  # the dets of a dyadic genus are determinants of its Jordan blocks
  K, _ = rationals_as_number_field()
  OK = maximal_order(K)
  p2 = prime_decomposition(OK, 2)[1][1]
  p3 = prime_decomposition(OK, 3)[1][1]
  for g in Hecke.quadratic_local_genera(K, p2, rank = 3, det_val = 3)
    L = representative(g)
    _, Gs, _ = jordan_decomposition(L, p2)
    d = dets(g)
    @test length(d) == length(g) == length(Gs)
    @test all(i -> valuation(d[i], p2) == ranks(g)[i] * scales(g)[i],
              1:length(g))
    @test all(i -> is_local_square(d[i] * det(Gs[i]), p2), 1:length(g))
  end

  # equality agrees with the older implementation
  G = Hecke.quadratic_local_genera(K, p2, rank = 2, det_val = 2)
  R = [representative(g) for g in G]
  for i in 1:length(G), j in 1:length(G)
    @test (G[i] == G[j]) == (i == j)
    @test (G[i] == G[j]) ==
          Hecke.is_locally_isometric_kirschmer(R[i], R[j], p2)
  end
  # pairs which only differ in the last condition of O'Meara 93:28,
  # compared with the genus symbols of integer lattices
  A(a, b, c) = ZZ[a b; b c]
  for (G1, G2) in [(diagonal_matrix(A(3, 3, 6), A(12, 12, 24)),
                    diagonal_matrix(A(9, 3, 2), A(36, 12, 8))),
                   (diagonal_matrix(A(1, 1, 2), A(4, 2, 4), ZZ[8;;]),
                    diagonal_matrix(A(3, 1, 2), A(4, 2, 4), ZZ[40;;]))]
    L1 = quadratic_lattice(K, gram = change_base_ring(K, G1))
    L2 = quadratic_lattice(K, gram = change_base_ring(K, G2))
    fl = genus(integer_lattice(gram = G1), 2) ==
         genus(integer_lattice(gram = G2), 2)
    @test !fl
    @test (genus(L1, p2) == genus(L2, p2)) == fl
    @test Hecke.is_locally_isometric_kirschmer(L1, L2, p2) == fl
  end
  # at an odd prime
  L = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 1, 3])))
  M = quadratic_lattice(K, gram = diagonal_matrix(K.([2, 2, 3])))
  N = quadratic_lattice(K, gram = diagonal_matrix(K.([1, 3, 9])))
  @test Hecke.is_locally_isometric_kirschmer(L, M, p3)
  @test is_locally_isometric(L, M, p3)
  @test !Hecke.is_locally_isometric_kirschmer(L, N, p3)
  @test !is_locally_isometric(L, N, p3)
end
