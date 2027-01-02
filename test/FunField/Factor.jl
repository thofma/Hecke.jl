@testset "Factor" begin
  kt, t = rational_function_field(GF(3), "t")
  ktx, x = kt[:x]
  F, a = function_field(x^2 + 1)
  Fy, y = F[:y]
  f = t*y^2 * (y^3 + t^3*a^3)^2
  fac = factor(f)
  @test unit(fac) * prod(p^e for (p, e) in fac) == f
  @test all(isone(degree(p)) for (p, _) in fac)
  f = t*y^2 * (y + t*a)^2
  fac = factor(f)
  @test unit(fac) * prod(p^e for (p, e) in fac) == f
  @test all(isone(degree(p)) for (p, _) in fac)

  # In characteristic two, shifting by a alone leaves this norm repeated.
  let
    kt, t = rational_function_field(GF(2), :t)
    K, a = function_field(t*polynomial(kt, [t^3 + t + 1, 1, 1]))
    _, y = polynomial_ring(K, :y)
    N = norm(y - a)
    z = gen(parent(N))
    @test N == z^2 + z + t^3 + t + 1
    f = y*(y - 1)
    N = norm(f)
    z = gen(parent(N))
    @test N == (z*(z - 1))^2
    fac = factor(f)
    @test evaluate(fac) == f
    @test length(fac) == 2
    @test all(isone(degree(p)) && isone(e) for (p, e) in fac)
  end

  # Characteristic five allows every division for a norm of degree four.
  let
    kt, t = rational_function_field(GF(5), :t)
    _, x = polynomial_ring(kt, :x)
    K, a = function_field(x^2 - t)
    _, y = polynomial_ring(K, :y)
    N = norm((y - a)*(y - 1))
    z = gen(parent(N))
    @test N == (z^2 - t)*(z - 1)^2
  end

  # The factors of the norm need not be monic over a rational function field.
  Qt, = rational_function_field(QQ, :t)
  Qtx, x = Qt[:x]
  K, a = function_field(x^2 + 1//2*x + 1, :a)
  Ky, y = K[:y]
  f = y - a
  fac = factor(f)
  @test evaluate(fac) == f
  @test all(isone(degree(p)) for (p, _) in fac)

  let
    Qt, t = rational_function_field(QQ, :t)
    Qtx, x = Qt[:x]
    # Multiplication by a unit in QQ(t) preserves absolute irreducibility.
    for c in (Qt(1), t, t + 1, t/(t + 1))
      @test is_absolutely_irreducible(c*(x^2 - t))
      @test !is_absolutely_irreducible(c*(x^2 - 2*t^2))
      @test !is_absolutely_irreducible(c*(x^2 - t^2))
    end
    @test is_absolutely_irreducible((t + 1)*x + t)
    for f in (zero(Qtx), one(Qtx), Qtx(t), Qtx(inv(t)))
      @test !is_absolutely_irreducible(f)
    end
  end

  # swinnerton_dyer(n, y) over a rational function field
  let
    Qt, t = rational_function_field(QQ, :t)
    Qty, y = Qt[:y]
    f = swinnerton_dyer(2, y)
    @test f == swinnerton_dyer([1, 2], y)
    @test degree(f) == 4
  end

  # inseparable extension
  let
    k, o = finite_field(9)
    kt, t = rational_function_field(k, "t")
    ktx, x = kt[:x]
    F, a = function_field(x^3 - t, "a")
    Fy, y = polynomial_ring(F, :x)
    f = o*(y^3 - t)
    @test !is_squarefree(f)
    fac = factor_squarefree(f)
    @test evaluate(fac) == f
    @test all(isone(degree(p)) for (p, _) in fac)
    fac = factor(f)
    @test evaluate(fac) == f
    @test length(fac) == 1
  end

  # swinnerton_dyer over QQ(t) has the roots sum(+-sqrt(-(t + v_i)))
  let
    Qt, t = rational_function_field(QQ, :t)
    Qty, y = Qt[:y]
    @test swinnerton_dyer([5], y) == y^2 + t + 5
    @test swinnerton_dyer([1, 2], y) == y^4 + 2*(2*t + 3)*y^2 + 1
  end

  # absolute factorization over a rational function field
  let
    Qt, t = rational_function_field(QQ, :t)
    Qtx, x = Qt[:x]
    fac = factor_absolute(x^2 - 2*t^2)
    @test length(fac) == 2
    (g, h), e = fac[2]
    @test e == 1
    @test degree(g) == 1 && degree(h) == 1
    xx = gen(parent(g))
    tt = gen(base_ring(parent(g)))
    @test g * h == xx^2 - 2*tt^2
  end
end
