@testset "Function field residue units" begin
  # Check the local filtration and CRT in both directions.
  kx, x = rational_function_field(GF(2), :x; cached = false)
  _, y = polynomial_ring(kx, :y; cached = false)
  F, _ = function_field(y - x; cached = false)
  S = finite_maximal_order(F)
  R = base_ring(S)
  t = gen(R)
  P, _ = only(Hecke.prime_decomposition(S, t^2 + t + 1))
  Q, _ = only(Hecke.prime_decomposition(S, t))
  W, _ = only(Hecke.prime_decomposition(S, t + 1))

  for (p, e, q) in ((P, 1, 4), (P, 4, 4), (Q, 3, 2))
    D, mD, mQ = Hecke._local_residue_unit_group(p, e, p^e)
    @test order(D) == (q - 1)*q^(e - 1)
    for d in D
      @test preimage(mD, mD(d)) == d
    end
    if e > 1
      u = mQ(one(S) + S(t)*Hecke.uniformizer(p))
      @test mD(preimage(mD, u)) == u
    end
  end

  g = P^2 * Q^3 * W
  B, mB = Hecke._residue_unit_group(g, factor(g))
  @test order(B) == 48
  for b in B
    @test preimage(mB, mB(b)) == b
  end
  a = codomain(mB)(one(S) + S(t^3 + t^2))
  @test mB(preimage(mB, a)) == a
end

@testset "Function field ray class group" begin
  # Check the finite ray presentation, both maps, and the order contract.
  @testset "Polynomial rings" begin
    for (p, e, n) in ((5, 2, 5), (2, 3, 4))
      kx, x = rational_function_field(GF(p), :x; cached = false)
      _, y = polynomial_ring(kx, :y; cached = false)
      F, t = function_field(y - x; cached = false)
      S = finite_maximal_order(F)
      g = ideal(S, S(t^e))
      G, m = ray_class_group(g)
      @test G isa FinGenAbGroup
      @test domain(m) === G
      @test elementary_divisors(G) == [n]
      c = preimage(m, ideal(S, S(1 + t)))
      @test order(c) == n
      for i in 0:(n - 1)
        I = m(i*c)
        @test order(I) === S
        @test isone(I + g)
        @test preimage(m, I) == i*c
      end
      @test is_trivial(first(ray_class_group(ideal(S, one(S)))))
    end
  end

  @testset "Laurent polynomial ring" begin
    kx, x = rational_function_field(GF(5), :x; cached = false)
    _, y = polynomial_ring(kx, :y; cached = false)
    F, t = function_field(y^2 - x*y + 1; cached = false)
    S = finite_maximal_order(F)
    g = ideal(S, S(t - 1))*ideal(S, S(t - 2))
    G, m = ray_class_group(g)
    @test is_trivial(G)
    @test preimage(m, ideal(S, S(t - 3))) == zero(G)
    @test preimage(m, m(zero(G))) == zero(G)
    B, mB = Hecke._residue_unit_group(g, factor(g))
    @test order(B) == 16
    R = codomain(mB)
    H, _ = sub(B, [preimage(mB, R(S(2))), preimage(mB, R(S(t)))], false)
    @test order(H) == order(B)
  end

  @testset "Nonsplit extension and exact order" begin
    kx, x = rational_function_field(GF(5), :x; cached = false)
    _, y = polynomial_ring(kx, :y; cached = false)
    F, t = function_field(y^2 + 2 - inv(x); cached = false)
    O = finite_maximal_order(F)
    M = identity_matrix(kx, 2)
    M[2, 1] = x
    S = order(O, M, one(kx))
    @test S !== O

    for (S, other) in ((O, S), (S, O))
      p = gen(base_ring(S))
      A, e = only(Hecke.prime_decomposition(S, p))
      @test e == 2
      @test A^2 == ideal(S, S(F(x)))
      P, _ = only(Hecke.prime_decomposition(S, p - 3))
      Q = ideal(S, [S(F(x) - 1), S(F(x)*(t - 2))])
      g = P*Q
      G, m = ray_class_group(g)
      @test elementary_divisors(G) == [8]
      @test domain(m) === G
      c = preimage(m, A)
      @test order(c) == 8
      @test preimage(m, A^2) == 2*c
      I = ideal(S, [S(F(x) - 1), S(F(x)*(t - 3))])
      @test preimage(m, I) == 3*c
      for i in 0:7
        I = m(i*c)
        @test order(I) === order(g)
        @test isone(I + g)
        @test preimage(m, I) == i*c
      end

      u = ideal(S, one(S))
      C, mC = ray_class_group(u)
      @test elementary_divisors(C) == [2]
      @test mC isa Hecke.FunctionFieldClassGroupMap
      @test domain(mC) === C
      @test preimage(mC, mC(C[1])) == C[1]
      @test preimage(mC, A) == C[1]

      B, mB = Hecke._residue_unit_group(g, factor(g))
      R = codomain(mB)
      U, mU = unit_group(S)
      H, _ = sub(B, [preimage(mB, R(mU(a))) for a in gens(U)], false)
      @test order(G)*order(H) == order(C)*order(B)

      @test_throws ArgumentError ray_class_group(ideal(S, zero(S)))
      @test_throws ArgumentError preimage(m, ideal(S, zero(S)))
      @test_throws ArgumentError preimage(m, P)
      @test_throws ArgumentError preimage(m, ideal(other, one(other)))
      @test_throws ArgumentError m(C[1])

      J = mC(C[1])
      g_repair = J*g
      H, mH = ray_class_group(g_repair)
      for h in gens(H)
        I = mH(h)
        @test order(I) === S
        @test isone(I + g_repair)
        @test preimage(mH, I) == h
      end
      @test any(h -> !iszero(preimage(mC, mH(h))), gens(H))
    end

    M[2, 1] = zero(kx)
    M[2, 2] = x
    Ononmax = order(O, M, one(kx))
    @test_throws ArgumentError ray_class_group(ideal(Ononmax, one(Ononmax)))
  end
end
