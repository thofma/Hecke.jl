@testset "Random" begin
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^32 + 2, "a")

  b = @inferred rand([a], -10:10)
  @test b isa AbsSimpleNumFieldElem
  @test_throws ErrorException rand(AbsSimpleNumFieldElem[], -10:10)

  b = @inferred rand(basis(K), 1:100, 10)
  @test count(!iszero, (coeff(b, i) for i in 0:31)) <= 10
  @test_throws ErrorException rand(AbsSimpleNumFieldElem[], -10:10, 5)
  @test_throws ErrorException rand([a, a^2], -10:10, -10)
  @test_throws ErrorException rand(basis(K), -10:10, 100)

  @inferred rand!(b, basis(K), 1:100, 20)
  @test count(!iszero, (coeff(b, i) for i in 0:31)) <= 20
  @test_throws ErrorException rand!(b, basis(K), 1:100, 120)
  @test_throws ErrorException rand!(b, basis(K), 1:100, -100)

  @inferred rand!(b, basis(K), 1:100)
  @test_throws ErrorException rand!(b, AbsSimpleNumFieldElem[], 1:100)
end

@testset "Polynomial" begin
  Qx, x = QQ["x"]
  K, _a = number_field(x^3 - 3*x - 1, "a")
  Kt, t = K["t"]
  f = t^4+(-28*_a^2 + 26*_a + 124)*t^2+(81*_a^2 + 504*_a + 936)
  @test @inferred is_irreducible(f)
  @test @inferred !is_irreducible(zero(Kt))
  @test @inferred !is_irreducible(one(Kt))

  f = x^3-7*x^2+6*x-1
  K, a = number_field(f, "a")
  Ky, y = K["y"]
  h = y^3+(15037//140*a^2 - 109//40*a - 915//14)*y^2+(16375724527//78400*a^2 - 993527643//4900*a + 393774209//11200)*y+(107296943419277//878080*a^2 - 2594040461688323//21952000*a + 17784340885567//878080)
  @assert is_irreducible(h)

  # modular gcdx needing more than one prime
  K, a = quadratic_field(-5)
  Ky, y = K["y"]
  B = ZZ(10)^40
  f = (y^2 + a*y + 3) * (y - (B + 1)*a)
  g = (y^2 + a*y + 3) * (y^3 + B + 7)
  d, u, v = Hecke.gcdx_modular(f, g)
  @test d == gcd(f, g)
  @test u*f + v*g == d
end

@testset "Is integral" begin
  Qx, x = QQ["x"]
  f = x^2 + 1
  K, a = number_field(f, "a")

  @test Hecke.is_integral(a) == true
  @test Hecke.is_integral(QQFieldElem(1, 2)*a) == false

  g = x^3 + 3
  L, b = number_field([f, g], "b")

  @test Hecke.is_integral(b[1]) == true
  @test Hecke.is_integral(QQFieldElem(1, 2)*b[1]) == false
end

@testset "Is integer or rational" begin
  Qx, x = QQ["x"]
  f = x^2 + 1//2
  K, a = number_field(f, "a")

  @test Hecke.is_integer(2*a^2) == true
  @test Hecke.is_integer(a^2) == false
  @test Hecke.is_rational(a^2) == true
  @test Hecke.is_rational(a) == false

  g = x^3 + 3
  L, b = number_field([f, g], "b")

  @test Hecke.is_integer(2*b[1]^2) == true
  @test Hecke.is_integer(b[1]^2) == false
  @test Hecke.is_rational(b[1]^2) == true
  @test Hecke.is_rational(b[1]) == false
end

@testset "PolyFactor" begin
  Zx, x = ZZ["x"]
  k, a = number_field(swinnerton_dyer(3, x))
  kt, t = k["t"]

  g = swinnerton_dyer(8, x)
  @test length(factor((t^2-a)*(t^3-a-1))) == 2 #Trager
  @test length(factor((t^2-a)*(t^3-a-1)*(t+a^2+1)*(t^5+t+a))) == 4 #Zassenhaus
  @test length(factor(change_base_ring(k, g))) == 8 # van Hoeij
  @test length(factor(t)) == 1
  @test length(factor(t^10)) == 1

  # Now the same with non-nice defining polynomial

  for i in 1:10
    n = rand(1:10)
    d = rand(1:10)
    k, a = number_field(n//d * change_base_ring(QQ, swinnerton_dyer(3, x)))
    kt, t = k["t"]
    g = swinnerton_dyer(8, x)
    @test length(factor((t^2-a)*(t^3-a-1))) == 2 #Trager
    @test length(factor((t^2-a)*(t^3-a-1)*(t+a^2+1)*(t^5+t+a))) == 4 #Zassenhaus
    @test length(factor(change_base_ring(k, g))) == 8 # van Hoeij
    @test length(factor(t)) == 1
    @test length(factor(t^10)) == 1
  end

  K, a = number_field(x - 1, "a")
  Kt, t = K["t"]
  f = t^5 -3 * t^4 - 104 * t^3 + 312 * t^2 + 400*t -1200
  @test length(factor(f)) == 5
  @test length(factor(f*t)) == 6

  for i in 1:10
    n = rand(1:10)
    d = rand(1:10)
    K, a = number_field(n//d * change_base_ring(QQ, x - 1), "a")
    Kt, t = K["t"]
    f = t^5 -3 * t^4 - 104 * t^3 + 312 * t^2 + 400*t -1200
    @test length(factor(f)) == 5
    @test length(factor(f*t)) == 6

    K, a = number_field(change_base_ring(QQ, x) - n//d, "a")
    Kt, t = K["t"]
    f = t^5 -3 * t^4 - 104 * t^3 + 312 * t^2 + 400*t -1200
    @test length(factor(f)) == 5
    @test length(factor(f*t)) == 6
  end

  #Tommys
  K, a = number_field(x^2 - x - 4)
  Ky, y = K["y"]
  f = y^16+(39)*y^14+(449)*y^12+(1794)*y^10+(2830)*y^8+(1794)*y^6+(449)*y^4+(39)*y^2+(1)
  @test length(factor(f)) == 2

  # Dan's example #76
  K, a = number_field(x^2 + x + 1, cached = false);
  Kt, t = K["t"]
  g = t^4-t^3-t+(1)
  @test length(factor(g)) == 3

  f = x^4 + 24*x^2+28
  K, a = number_field(f, "a", cached = false);
  g = x^8-1
  @test length(factor(K, g)) == 4

  K, a = number_field(x^3 - 2, "a")
  Kx, x = polynomial_ring(K, "x")
  fa = factor(x^4+(1//2*a^2 + 1*a + 2)*x^3+(a^2 + 2*a + 2)*x^2+(1//2*a^2 + 1*a + 2)*x+1)
  @test length(fa) == 3

  # 1072
  R, x = polynomial_ring(QQ, "x");
  F, z = number_field(x^2+1);
  f = polynomial(F, [1, 2, 3])
  facts = factor(f)
  @test unit(facts) * prod(p^e for (p, e) in facts) == f
  facs = factor_squarefree(f)
  @test unit(facts) * prod(p^e for (p, e) in facts) == f
end

@testset "Root computation" begin
  Qx, x = QQ["x"]
  f = x^3-39*x-65
  K, a = number_field(f, "a")
  r = @inferred roots(K, f)
  @test length(r) == 3
  @test all(iszero, (f(b) for b in r))
end

@testset "Norm" begin
  Qx, xQ = QQ["x"]
  F, _ = number_field(xQ^2-2)
  Fx, xF = F["x"]
  d = degree(F)
  for i in 0:11
    @test norm(xF^i + xF^(i+1)) == xQ^(i*d) * norm(xF+1)
  end
end

@testset "Norm of factored element" begin
  Qx, x = QQ["x"]
  f = x^3 - 2
  K, a = number_field(f, "a")
  Kt, t = K["t"]
  L, b = number_field(x^6 - 6*x^4 - 4*x^3 + 12*x^2 - 24*x - 4)
  h = hom(K, L, -12//155*b^5 - 9//310*b^4 + 16//31*b^3 + 78//155*b^2 - 76//155*b + 182//155)
  z = -3*b^5 - 4*b^3 + 3*b^2 + 6*b + 2
  @test norm(h, z) == 1620*a^2 - 3342*a + 1120
  @test evaluate(norm(h, FacElem(z))) == evaluate(FacElem(K, Dict(1620*a^2 - 3342*a + 1120 => 1)))
  @test evaluate(norm(h, FacElem(L))) == evaluate(FacElem(K))
end

@testset "compact presentation" begin
  Qx, x = QQ[:x]
  f = 8*x^3 + 4*x^2 - 1//3*x-1
  k, a = number_field(f; cached = false)
  ok = maximal_order(k)
  b = 24*a
  @test Hecke.evaluate_mod(FacElem(b)^3, b^3*ok) == b^3
  @test evaluate(Hecke.compact_presentation(FacElem(b)^3)) == b^3
end

@testset "adaptive CRT evaluation" begin
  # Reconstruct exactly, including after a long run of unusable primes.
  Qx, x = QQ[:x]
  for f in (x^4 - x - 1, x^7 - x - 1, 2*x^2 + 1)
    K, a = number_field(f; cached = false)
    O = maximal_order(K)
    z = FacElem(K, Dict(a + 1 => ZZ(5), a - 1 => ZZ(-3)))
    value = evaluate(z)
    e = ZZ(2)^20
    cancellation = FacElem(K, Dict(a + 1 => e, a - 1 => e,
                                  a^2 - 1 => -e, a + 2 => ZZ(1)))
    for (u, expected) in ((z, value), (cancellation, a + 2),
                          (FacElem(K), one(K)))
      @test Hecke.evaluate_mod(u, expected*O) == expected
    end
  end

  # Put the first 32 candidate primes in the denominator to trigger an
  # increase of the degree cutoff.
  K, a = number_field(x^4 - x - 1; cached = false)
  O = maximal_order(K)
  p = ZZ(Hecke.p_start)
  d = ZZ(1)
  for _ in 1:32
    p = next_prime(p)
    d *= p
  end
  expected = inv(K(d))
  u = FacElem(K(d))^-1
  @test Hecke.evaluate_mod(u, expected*O) == expected
  @test Hecke.evaluate_mod(FacElem(a + 1), (a + 1)*O) == a + 1
end

@testset "CRT projection of factored elements" begin
  # Compare residue components against products expanded in the number field.
  Qx, x = QQ[:x]
  K, a = number_field(x^2 + 1, "a")
  env = Hecke.modular_init(K, 13)
  for count in (0, 100)
    factors = Dict(K(1 + 13*i) => ZZ(-1) for i in 1:count)
    expected = inv(K(prod((1 + 13*i for i in 1:count); init = ZZ(1))))
    for exponent in (0, 1, 3, 12)
      factors[a - 5] = ZZ(exponent)
      z = FacElem(K, factors)
      reduced = copy(Hecke.modular_proj(z, env))
      @test reduced == Hecke.modular_proj(expected * (a - 5)^exponent, env)
    end
    factors[a - 5] = ZZ(-12)
    @test_throws DivideError Hecke.modular_proj(FacElem(K, factors), env)
  end
end

@testset "Number-field coefficient reconstruction" begin
  # Recover two given fractions with an intervening zero coefficient.
  Qx, x = QQ[:x]
  K, a = number_field(x^3 - 2, "a")
  p = ZZ(101)
  u = mod(-3*invmod(ZZ(7), p), p) + mod(2*invmod(ZZ(5), p), p)*a^2
  @test rational_reconstruction(u, p) == (true, 2//5*a^2 - 3//7)
  @test !first(rational_reconstruction(K(8), p))
end

@testset "Number-field CRT on coefficients and entries" begin
  # The Gaussian field splits at 5, is inert at 3 and ramifies at 2.
  Qx, x = QQ[:x]
  K, a = number_field(x^2 + 1, "a"; cached = false)
  @test isempty(Hecke.modular_init(K, 3; deg_limit = 1))
  for lazy in (false, true)
    @test_throws Hecke.BadPrime Hecke.modular_init(K, 2; lazy)
  end
  inert = Hecke.modular_init(K, 3; lazy = true)
  @test Hecke.modular_lift(Hecke.modular_proj(a + 1, inert), inert) == a + 1

  split = Hecke.modular_init(K, 5; deg_limit = 1)
  @test sprint(show, split) == "modular environment for p=5, using 2 ideals"
  @test sort([Int(coeff(gen(F), 0)) for F in split.fld]) == [2, 3]
  for limit in (1, 2)
    restricted = Hecke.modular_init(K, 5; deg_limit = limit, max_split = 1)
    @test Int(coeff(gen(only(restricted.fld)), 0)) in (2, 3)
  end

  L, _ = number_field(x^2 + 1//5, "b")
  @test_throws Hecke.BadPrime Hecke.modular_init(L, 5)

  R, t = K[:t]
  f = (a + 1)*t^4 + (-5 + 2*a)*t^2 + 1//2 - a
  expected = (a + 1)*t^4 + 2*a*t^2 + 3 + 4*a
  @test Hecke.modular_lift(Hecke.modular_proj(f, split), split) == expected
  @test Hecke.modular_lift(Hecke.modular_proj(R(2 + 3*a), split), split) == R(2 + 3*a)
  @test_throws Hecke.BadPrime Hecke.modular_proj(R(a/5), split)

  O = equation_order(K)
  entries = [a, 1 - a, one(K), 2 + a]
  expected_matrices = [matrix(F, 2, 2, [gen(F), 1 - gen(F), one(F), 2 + gen(F)])
                       for F in split.fld]
  @test Hecke.modular_proj(matrix(K, 2, 2, entries), split) == expected_matrices
  @test Hecke.modular_proj(matrix(O, 2, 2, O.(entries)), split) == expected_matrices
end

@testset "Number-field power products" begin
  # Include inactive factors and compare against a direct power product.
  Qx, x = QQ[:x]
  K, a = number_field(x^2 + 1, "a")
  for exponents in ([2, -3, 0], [23, -20, 3])
    bases = [a, a + 1, a - 1]
    z = FacElem(K, Dict(bases .=> ZZ.(exponents)))
    @test evaluate(z) == prod(b^e for (b, e) in zip(bases, exponents))
  end
end
