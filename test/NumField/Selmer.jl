@testset "Selmer" begin
  k, a = wildanger_field(3, 13);
  zk = maximal_order(k);
  S = collect(keys(factor(6*zk)));
  Sel, map = pselmer_group_fac_elem(2, S);
  g = evaluate(map(Sel[3]));
  # Use an integral radicand in the same square class.
  K, _ = radical_extension(2, g*denominator(g, zk)^2);
  ZK = maximal_order(K);
  @test issubset(Set(keys(factor(discriminant(ZK)))) , S)

  sel, mmap = pselmer_group_fac_elem(2, [-1, 2, 3]);
  h = hom(Sel, sel, [preimage(mmap, Hecke.factored_norm(map(g), parent = codomain(mmap))) for g = gens(Sel)]);
  k, mk = kernel(h);

  # The auxiliary class-group prime cursor must not overwrite the requested
  # Selmer exponent. Over Q(sqrt(-14)), the primes above 2 leave an even
  # class-group index, so this executes that cursor before forming the
  # 2-Selmer quotient.
  Qx, x = QQ["x"]
  L, _ = number_field(x^2 + 14, "b")
  OL = maximal_order(L)
  S2 = first.(prime_decomposition(OL, 2))
  Sel2, mSel2 = pselmer_group_fac_elem(2, S2)
  @test order(Sel2) == 8
  for value in (L(-1), L(2))
    coordinate = preimage(mSel2, codomain(mSel2)(value))
    @test is_square(evaluate(mSel2(coordinate)) / value)
  end

  # Auxiliary prime classes can be dependent modulo 2 in the class group.
  M, _ = number_field(x^2 + 17, "c")
  S5 = first.(prime_decomposition(maximal_order(M), 5))
  Sel5, mSel5 = pselmer_group_fac_elem(2, S5)
  @test order(Sel5) == 8
  @test all(g -> iszero(g) || !is_square(evaluate(mSel5(g))), Sel5)
end

# Exercise the exact inverse on class group lifts, units and valuation lifts.
@testset "Number field Selmer groups" begin
  K, a = quadratic_field(-5)
  O = maximal_order(K)
  P = only(prime_decomposition(O, 2))[1]
  for algo in (:raw, :compRep)
    G0, m0 = selmer_group(K, 4; algo)
    @test elementary_divisors(G0) == [2, 2]
    G, m = selmer_group_fac_elem(4, [P]; algo)
    @test elementary_divisors(G) == [2, 4]

    R = codomain(m)
    g2 = preimage(m, R(K(2)))
    g4 = preimage(m, R(K(4)))
    @test order(g2) == 4
    @test 2*g2 == g4
    @test !iszero(preimage(m0, K(4)))
    @test_throws ArgumentError preimage(m0, K(2))
    @test_throws ArgumentError preimage(m, R(K(3)))

    z = (1 + a)//3
    for g in G0
      x = m0(g)
      @test preimage(m0, x*z^4) == g
      @test preimage(m0, x) == g
    end
    for g in G
      x = m(g)
      @test preimage(m, x) == g
      @test preimage(m, x*R(z)^4) == g
      @test all(P -> iszero(mod(valuation(x, P), 4)),
                keys(factor(21*O)))
    end
    _, me = selmer_group(K, 4, [P]; algo)
    for x in (K(-1), K(2), K(1)//2, K(4), K(1)//4)
      @test is_power(me(preimage(me, x))//x, 4)[1]
    end
    _, legacy = pselmer_group(2, [P]; algo, check = false)
    @test is_square(legacy(preimage(legacy, K(2)))//K(2))
  end

  G, m = selmer_group(K, 3, [P])
  @test elementary_divisors(G) == [3]
  @test order(preimage(m, K(2))) == 3
  @test_throws ArgumentError preimage(m, K(3))
  G, m = selmer_group_fac_elem(K, 1, [P]; algo = :compRep)
  @test isone(order(G))
  @test isone(evaluate(m(zero(G))))
  @test iszero(preimage(m, codomain(m)(a)))
  @test_throws ArgumentError preimage(m, codomain(m)(zero(K)))
  @test_throws ArgumentError selmer_group(K, 0)
  @test_throws ArgumentError selmer_group(4, typeof(P)[])
  @test_throws ArgumentError selmer_group(K, 4, [ideal(O, 4)])
  @test_throws ArgumentError selmer_group(K, 4; algo = :invalid)

  L, b = quadratic_field(-17)
  H, h = selmer_group(L, 6, [])
  @test elementary_divisors(H) == [2, 2]
  for g in H
    @test preimage(h, h(g)*((b + 1)//2)^6) == g
  end

  M, c = quadratic_field(5)
  H, h = selmer_group(M, 6)
  @test elementary_divisors(H) == [2, 6]
  u = (1 + c)//2
  @test order(preimage(h, u)) == 6
  @test_throws ArgumentError preimage(h, zero(M))

  _, hf = selmer_group_fac_elem(M, 6)
  R = codomain(hf)
  p = M(next_prime(2^30))
  @test preimage(hf, R(p*u) * inv(R(p))) == preimage(hf, R(u))
end

# Compare evaluated and factored rational representatives and the legacy sign.
@testset "Rational Selmer groups" begin
  G, m = selmer_group(QQ, 4, [2, 3, 2])
  @test elementary_divisors(G) == [2, 4, 4]
  for g in G
    @test preimage(m, m(g) * (-5//7)^4) == g
  end
  for f in (selmer_group, selmer_group_fac_elem)
    H, h = f(QQ, 2)
    @test elementary_divisors(H) == [2]
    @test order(preimage(h, codomain(h)(QQ(-1)))) == 2
    @test_throws ArgumentError preimage(h, codomain(h)(QQ(0)))
    @test_throws ArgumentError preimage(h, codomain(h)(QQ(2)))
  end

  H, h = selmer_group_fac_elem(4, ZZRingElem[2]; algo = :compRep)
  R = codomain(h)
  @test elementary_divisors(H) == [2, 4]
  @test preimage(h, R(QQ(-25))^2 * R(QQ(-1//2))) ==
        preimage(h, R(QQ(-1//2)))
  @test preimage(h, R(QQ(1//25))^2) == zero(H)
  x = R(QQ(-4//9))^2
  ok, root = is_power(x, 4)
  @test ok && parent(root) === R && root^4 == x
  @test_throws ArgumentError preimage(h, R(QQ(5//2)))
  _, h = selmer_group(QQ, 4, [2]; check = false)
  @test iszero(preimage(h, QQ(5)))

  H, h = selmer_group(QQ, 3, [2])
  @test elementary_divisors(H) == [3]
  @test preimage(h, QQ(-2)) == preimage(h, QQ(2))
  H, h = selmer_group(QQ, 1, [2])
  @test isone(order(H))
  @test iszero(preimage(h, QQ(-7//5)))
  @test_throws ArgumentError selmer_group(QQ, 4, [-1, 2])
  @test_throws ArgumentError selmer_group(QQ, 4, [4])
  @test_throws ArgumentError selmer_group(QQ, -2)

  H, h = pselmer_group(2, [2, -1])
  @test h(H[1]) == QQ(2)
  @test h(H[2]) == QQ(-1)
  H, h = pselmer_group(2, [2])
  @test isone(length(gens(H)))
  @test_throws ArgumentError preimage(h, QQ(-2))
  @test_throws ArgumentError pselmer_group(3, [-1, 2])
end
