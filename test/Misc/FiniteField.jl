@testset "Multiplicative generator" begin
  fields = FinField[
    GF(31),
    GF(ZZRingElem(31)),
    GF(ZZRingElem(31), 2, :a),
  ]

  for F in fields
    g = multiplicative_generator(F)
    n = order(F) - 1
    @test all(l -> !isone(g^div(n, l)), prime_divisors(n))
    @test multiplicative_generator(F) === g
  end
end

@testset "fpField" begin

  for p in [31, 11, 101]
    F = GF(p)
    G, mG = unit_group(F)
    #Test generator
    g = mG(G[1])
    g1 = g
    for i = 2:p-2
      g1 *= g
      @test !isone(g1)
    end
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      elG = mG\x
      @test mG(elG) == x
    end

    G1, mG1 = unit_group(F, n_quo = 5)
    @test order(G1) == 5
    g = mG1(G1[1])
    g = g^(div(order(F)-1, 5))
    @test !isone(g)
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      c = mG1\x
      el = mG1(c)
      if el != x
        dl = mG\(el*inv(x))
        @test iszero(mod(dl[1], 5))
      end
    end
  end
end


@testset "FpField" begin

  for p in [31, 11, 101]
    F = GF(ZZRingElem(p))
    G, mG = unit_group(F)
    #Test generator
    g = mG(G[1])
    g1 = g
    for i = 2:p-2
      g1 *= g
      @test !isone(g1)
    end
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      elG = mG\x
      @test mG(elG) == x
    end

    G1, mG1 = unit_group(F, n_quo = 5)
    @test order(G1) == 5

    g = mG1(G1[1])
    g = g^(div(order(F)-1, 5))
    @test !isone(g)
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      c = mG1\x
      el = mG1(c)
      if el != x
        dl = mG\(el*inv(x))
        @test iszero(mod(dl[1], 5))
      end
    end
  end
end

@testset "fqPolyRepField" begin

  for p in [31, 11, 101]
    F = finite_field(p, 2)[1]
    G, mG = unit_group(F)
    #Test generator
    g = mG(G[1])
    g1 = g
    for i = 2:p^2-2
      g1 *= g
      @test !isone(g1)
    end
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      elG = mG\x
      @test mG(elG) == x
    end

    G1, mG1 = unit_group(F, n_quo = 5)
    @test order(G1) == 5
    g = mG1(G1[1])
    g = g^(div(order(F)-1, 5))
    @test !isone(g)

    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      c = mG1\x
      el = mG1(c)
      if el != x
        dl = mG\(el*inv(x))
        @test iszero(mod(dl[1], 5))
      end
    end
  end
end

@testset "FqPolyRepField" begin

  for p in [31, 11, 101]
    _ = finite_field(ZZRingElem(p), 2, "a")[1]
    _ = finite_field(ZZRingElem(p), 2, 'a')[1]
    F = finite_field(ZZRingElem(p), 2, :a)[1]
    G, mG = unit_group(F)
    #Test generator
    g = mG(G[1])
    g1 = g
    for i = 2:p^2-2
      g1 *= g
      @test !isone(g1)
    end
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      elG = mG\x
      @test mG(elG) == x
    end

    G1, mG1 = unit_group(F, n_quo = 5)
    @test order(G1) == 5
    g = mG1(G1[1])
    g = g^(div(order(F)-1, 5))
    @test !isone(g)

    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      c = mG1\x
      el = mG1(c)
      if el != x
        dl = mG\(el*inv(x))
        @test iszero(mod(dl[1], 5))
      end
    end
  end
end

@testset "FqField" begin

  for p in [31, 11, 101]
    _ = GF(ZZRingElem(p), 2, "a")
    _ = GF(ZZRingElem(p), 2, 'a')
    F = GF(ZZRingElem(p), 2, :a)
    G, mG = unit_group(F)
    #Test generator
    g = mG(G[1])
    g1 = g
    for i = 2:p^2-2
      g1 *= g
      @test !isone(g1)
    end
    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      elG = mG\x
      @test mG(elG) == x
    end

    G1, mG1 = unit_group(F, n_quo = 5)
    @test order(G1) == 5
    g = mG1(G1[1])
    g = g^(div(order(F)-1, 5))
    @test !isone(g)

    for i = 1:5
      x = rand(F)
      while iszero(x)
        x = rand(F)
      end
      c = mG1\x
      el = mG1(c)
      if el != x
        dl = mG\(el*inv(x))
        @test iszero(mod(dl[1], 5))
      end
    end
  end
end

@testset "Field extension coordinates over finite fields" begin
  # Check native prime bases, an embedded subfield, and a Frobenius twist.
  K, a = finite_field(3, 2, :a; cached = false)
  L, b = finite_field(3, 4, :b; cached = false)
  sigma = Hecke.Nemo.embed(K, L)
  native = Hecke.FieldExtensionContext(L, K)
  embedded = Hecke.FieldExtensionContext(sigma)
  @test basis(native) == basis(embedded) == [one(L), b]
  @test image(native, sigma(a)*b) == [zero(K), a]
  @test image(embedded, sigma(a)*b) == [zero(K), a]

  frob(x) = x^3
  frobenius = Hecke.Nemo.FinFieldMorphism(K, K, frob, frob)
  twisted = Hecke.FieldExtensionContext(frobenius)
  @test basis(twisted) == [one(K)]
  @test image(twisted, a) == [frob(a)]
  @test preimage(twisted, [a]) == frob(a)
  @test image(Hecke.FieldExtensionContext(K, K), a) == [a]

  P = Native.GF(3)
  Px, x = P["x"]
  relative = Hecke.RelFinField(x^2 + 1, :c)
  @test_throws ArgumentError Hecke.FieldExtensionContext(relative, relative)

  for (ctx, inclusion, v, t, w) in
      ((native, sigma, [a, a + 1], a, b + 1),
       (embedded, sigma, [a, a + 1], a, b + 1),
       (twisted, frobenius, [a], a, a + 1))
    u = preimage(ctx, v)
    @test parent(u) === parent(w)
    @test image(ctx, u) == v
    coords = image(ctx, w)
    @test all(s -> parent(s) === K, coords)
    @test preimage(ctx, coords) == w
    @test image(ctx, inclusion(t)*w + u) == [t*s for s in coords] + v
    @test image(ctx, zero(w)) == fill(zero(K), length(v))
  end

  for (F, P) in ((Native.finite_field(3, 2)[1], Native.GF(3; cached = false)),
                 (Native.finite_field(ZZ(3), 2)[1], Native.GF(ZZ(3))),
                 (K, GF(3, 1, :p; cached = false)))
    ctx = Hecke.FldToVecMor(F, P)
    v = P.([2, 1])
    w = gen(F) + 2
    u = preimage(ctx, v)
    @test u == w
    @test parent(u) === F
    coords = image(ctx, w)
    @test coords == v
    @test all(s -> parent(s) === P, coords)
    @test preimage(ctx, coords) == w
    @test image(ctx, F(2)*w) == [P(2)*s for s in coords]
  end
end

@testset "SplittingField - FinField" begin
  k = GF(3)
  kt, t = k["t"]
  K = splitting_field(t^6-2)
  @test absolute_degree(K) == 2
  K, r = splitting_field(t^6-2, do_roots = true)
  @test length(r) == 2

  K = splitting_field(t^6-t-1)
  @test degree(K) == 6

  Ks,s = K["s"]
  E, r = splitting_field(s^5-5*s+2*s^2+1, do_roots = true)

  @test absolute_degree(E) == 30
  @test length(r) == 5
end

let
  F = GF(3,4)
  a = gen(F)
  for i in 1:10
    i = rand(0:3^4 - 1)
    b = a^i
    m = disc_log(a, b)
    # a is not promised to be primitive
    @test a^m == b
  end
end

let # #2237
  F = GF(37)
  R,t = F[:t]
  f = t^14 + 26*t^13 + 18*t^12 + 9*t^11 + 30*t^10 + 4*t^9 + 16*t^8 + 29*t^7 + 34*t^6 + 23*t^5 + 8*t^4 + 28*t^3 + 10*t^2 + 11*t + 32
  L, mL = Hecke.field_extension(f)
  U, mU = unit_group(L)
  @test order(U) == ZZ(37)^14 - 1
end

@testset "Reduction of number field elements" begin
  Qx, x = QQ["x"]
  k, a = number_field(x^7 - 3*x + 5, "a")

  # denominators are units mod every p below; length 7 exceeds 2*degree(K),
  # which forces the reduction to divide by the modulus
  b = (2//3)*a^6 - 5*a^4 + (1//7)*a + 11//5

  # image of b under a -> gen(K)
  img(K, b) = sum(K(coeff(b, i)) * gen(K)^i for i in 0:degree(parent(b))-1)

  let p = 11
    K, _ = Native.finite_field(p, 2, "g")
    for Rx in [polynomial_ring(Native.GF(p), "t")[1],
               polynomial_ring(residue_ring(ZZ, p)[1], "t")[1]]
      c = K()
      Hecke._nf_to_fq!(c, b, K, Rx())
      @test c == img(K, b)
    end
  end

  for p in [11, next_prime(ZZ(2)^70)]
    Fx, _ = polynomial_ring(Native.GF(ZZ(p)), "t")

    K, _ = Native.finite_field(ZZ(p), 2, "g")
    c = K()
    Hecke._nf_to_fq!(c, b, K, Fx())
    @test c == img(K, b)

    # d = 1, 2, 5 cover all fq_default backends
    for d in [1, 2, 5]
      K = GF(p, d)
      c = K()
      Hecke._nf_to_fq!(c, b, K, Fx())
      @test c == img(K, b)
    end
  end
end

@testset "Factored evaluation with a large exponent" begin
  # In characteristic 3, -1 raised to this odd exponent is -1.
  F, _ = Native.finite_field(3, 2, "a")
  z = FacElem([-one(F)], [ZZ(2)^80 + 1])
  @test evaluate(z) == -one(F)
end

@testset "Finite-field power products" begin
  # Compare positive and negative exponents against direct expansion.
  F, a = Native.finite_field(3, 2, "a")
  P = Native.GF(17)
  for (K, b) in ((F, a), (P, P(3)))
    @test evaluate(FacElem(K)) == one(K)
    @test evaluate(FacElem([b], [ZZ(-3)])) == b^-3
    bases = [b, b + 1, b - 1]
    for exponents in ([2, -3, 0], [23, -20, 3])
      z = FacElem(K, Dict(bases .=> ZZ.(exponents)))
      @test evaluate(z) == prod(b^e for (b, e) in zip(bases, exponents))
    end
  end
end

@testset "Simultaneous finite-field exponentiation" begin
  # Include exponents with different bit lengths and a zero exponent.
  F, a = Native.finite_field(3, 2, "a")
  bases, exponents = [a, a + 1, a - 1, -a], [0, 3, 5, 1]
  expected = prod(b^e for (b, e) in zip(bases, exponents))
  for T in (Int, ZZRingElem)
    triples = [(b, e, nbits(e)) for (b, e) in zip(bases, T.(exponents))]
    @test Hecke.inner_eval(triples) == expected
  end
end
