@testset "Poly" begin

  function _test_sturm()
    s = rand(1:20)
    Zx = Hecke.Globals.Zx
    M = random_symmetric_matrix(s)
    f = charpoly(Zx, M)

    while iszero(f)
      M = random_symmetric_matrix(s)
      f = charpoly(Zx, M)
    end

    npos = Hecke.n_positive_roots(f)
    nreal = Hecke.n_real_roots(f)

    p = 64

    local sgtpos
    local l

    while p < 4096
      l = roots(ArbField(p, cached = false), f)
      sgtpos = count(is_positive, l)
      sgtneg = count(is_negative, l)
      sgtz = count(iszero, l)
      if sgtpos + sgtneg + sgtz != length(l)
        p *= 2
      else
        break
      end
      if p > 4096
        error("Precision issue")
      end
    end
    return sgtpos == npos && nreal == length(l)
  end

  function random_symmetric_matrix(x::Int)
    M = zero_matrix(ZZ, x, x)
    for i = 1:x
      for j= i:x
        a = rand(1:5)
        M[i, j] = a
        M[j, i] = a
      end
    end
    return M
  end

  for i = 1:20
    @test _test_sturm()
  end

  for R in [ZZ, QQ]
    _, x = R["x"]
    f = x^5 + x^2 - x

    @test Hecke.n_real_roots(f) == 3
    @test Hecke.n_real_roots(f^2) == 3
    @test Hecke.n_positive_roots(f) == 1
    @test Hecke.n_positive_roots(f * x^3) == 1

    f = x^10 + x^9 - x^8 + x^7 - x^6 + x^5 - x^4 - x^3 - x
    @test Hecke.n_real_roots(f) == 4
    @test Hecke.n_real_roots(f^2) == 4
    @test Hecke.n_positive_roots(f) == 1
    @test Hecke.n_positive_roots(f^2 * x^3) == 1

    @test Hecke.n_positive_roots((x - 1)^2) == 1
    @test Hecke.n_positive_roots((x - 1)^2, multiplicities = true) == 2
  end
end

@testset "roots" begin
  o = cyclotomic_field(2)[1](1)
  @test issetequal(roots(o, 2), [o, -o])
  o = cyclotomic_field(1)[1](1)
  @test issetequal(roots(o, 2), [o, -o])

  o, a = cyclotomic_field(4)
  _, x = o["x"]
  @test length(roots(x^2-a^2//4)) == 2

  Qx,x = polynomial_ring(QQ,"x")
  K, a = number_field(x^4+2, "a")
  R, y = polynomial_ring(K,"y")
  f = y^2 + 2*y + 1
  @test roots(f) == [K(-1)]

  K, a = number_field(x^2-5, "a")
  R, x = polynomial_ring(K)
  f = 3*x^4 + 5*x^3 - 15*x^2 + 15*x
  @test roots(f) == [K(0)]

  K, a = number_field(x^4+2, "a") #relative
  R, y = polynomial_ring(K,"y")
  f = y^2 + 2*y + 1
  @test roots(f) == [K(-1)]
end

@testset "squarefreeness" begin
  Qx, x = QQ["x"]
  @test @inferred is_squarefree(x)
  @test @inferred is_squarefree(2*x^0)
  @test @inferred !is_squarefree(0*x^0)
  @test @inferred !is_squarefree(2*x^2)
  @test @inferred is_squarefree(x * (x + 1))
  @test @inferred !is_squarefree(x * (x + 1)^2)

  Zx, x = ZZ["x"]
  @test @inferred is_squarefree(x)
  @test @inferred is_squarefree(2*x^0)
  @test @inferred !is_squarefree(0*x^0)
  @test @inferred !is_squarefree(2*x^2)
  @test @inferred is_squarefree(x * (x + 1))
  @test @inferred !is_squarefree(x * (x + 1)^2)

  F, a = rational_function_field(GF(3), "a")
  Fx, x = F["x"]
  @test @inferred is_squarefree(x)
  @test @inferred is_squarefree(2*x^0)
  @test @inferred !is_squarefree(0*x^0)
  @test @inferred !is_squarefree(2*x^2)
  @test @inferred is_squarefree(x^3 - a)
  @test @inferred is_squarefree(2*x)
  @test @inferred is_squarefree(x)
end

@testset "Field extension coordinates over a rational function field" begin
  # Check native power-basis coordinates with nonconstant coefficients.
  K, t = rational_function_field(GF(3), :t; cached = false)
  Ky, y = K["y"]
  L, a = function_field(y^2 - t)
  ctx = Hecke.FieldExtensionContext(L, K)
  v = [t, inv(t + 1)]
  x = L(v[1]) + L(v[2])*a
  @test basis(ctx) == [one(L), a]
  @test parent(preimage(ctx, v)) === L
  @test image(ctx, preimage(ctx, v)) == v
  coords = image(ctx, x)
  @test all(s -> parent(s) === K, coords)
  @test preimage(ctx, coords) == x
  @test image(ctx, L(t)*x + a) == [t*s for s in coords] + [zero(K), one(K)]
  @test image(ctx, zero(L)) == [zero(K), zero(K)]
end

@testset "Cyclotomic polynomials" begin
  listp = Hecke.primes_up_to(50)
  for i in 1:20
    Fp, _ = finite_field(rand(listp), cached=false)
    Fpt, _ = polynomial_ring(Fp, "t", cached=false)
    chi = @inferred cyclotomic_polynomial(rand(1:100), Fpt)
    @test is_cyclotomic_polynomial(chi)
    F, z = cyclotomic_field(3*i, cached = false)
    @test is_cyclotomic_polynomial(minpoly(z))
  end
  @test_throws ArgumentError cyclotomic_polynomial(-1)
end

# fix lazy_ factor overflow
@testset "lazt_factor" begin
  F = GF(2267)
  Fx, x = F["x"]
  f = x^8 + 319*x^7 + 1798*x^6 + 1177*x^5 + 1083*x^4 + 2070*x^3 + 2075*x^2 + 1937*x + 1896
  @test collect(Hecke.lazy_factor(f)) == [f]
end

@testset "isolating roots" begin
  QQx, x = QQ[:x]
  QQ1, _ = number_field(x-1)
  P = only(infinite_places(QQ1))
  QQ1y, y = QQ1[:y]
  n = Hecke.n_positive_roots((y-1//10000)*(y-2//10000)*(y-100), Hecke.embedding(P))
  @test n == 3
end

@testset "numerical roots" begin
  QQx, x = QQ[:x]
  f = x^3-2
  r = roots(f)
  @test length(r) == 0

  r = roots(ArbField(100), f)
  @test length(r) == 1
  fa = factor(ArbField(100), f)
  @test Set(degree.(first.(fa))) == Set([1,2])
  r = roots(RealField(), f)
  @test length(r) == 1
  fa = factor(RealField(), f)
  @test Set(degree.(first.(fa))) == Set([1,2])


  r = roots(AcbField(100), f)
  @test length(r) == 3
  fa = factor(AcbField(100), f)
  @test Set(degree.(first.(fa))) == Set([1])
  r = roots(ComplexField(), f)
  @test length(r) == 3
  fa = factor(ComplexField(), f)
  @test Set(degree.(first.(fa))) == Set([1])

  ZZx, x = ZZ[:x]
  f = x^3-2
  r = roots(f)
  @test length(r) == 0

  r = roots(ArbField(100), f)
  @test length(r) == 1
  fa = factor(ArbField(100), f)
  @test Set(degree.(first.(fa))) == Set([1,2])
  r = roots(RealField(), f)
  @test length(r) == 1
  fa = factor(RealField(), f)
  @test Set(degree.(first.(fa))) == Set([1,2])

  r = roots(AcbField(100), f)
  @test length(r) == 3
  fa = factor(AcbField(100), f)
  @test Set(degree.(first.(fa))) == Set([1])
  r = roots(ComplexField(), f)
  @test length(r) == 3
  fa = factor(ComplexField(), f)
  @test Set(degree.(first.(fa))) == Set([1])

  r = roots(GF(5), f)
  @test length(r) == 1

  r = roots(GF(5, 2), f)
  @test length(r) == 3

  fa = factor(GF(5), f)
  @test Set(degree.(first.(fa))) == Set([1,2])

  fa = factor(6*x)
  @test length(fa) == 3

  fa = factor(QQ, 6*x)
  @test length(fa) == 1

  #
  let
    K, = rationals_as_number_field()
    Ky, y = K["y"]
    f = y^4 - 46720785304//289510225*y^3 + 11506176//289510225*y^2 + 20030976//1412245*y - 2985984//289510225
    @test Hecke.n_positive_roots(f, real_embeddings(K)[1]) == 3
  end
end

@testset "hensel" begin
  Zx, x = ZZ["x"]
  f = x^2 + x + 1
  h = one(Zx)
  (gg, hh) = hensel_lift(f, f, h, ZZ(2), 2)
  @test mod(gg * hh, ZZ(4)) == mod(f, ZZ(4))
  (gg, hh) = hensel_lift(f, h, f, ZZ(2), 2)
  @test mod(gg * hh, ZZ(4)) == mod(f, ZZ(4))
end

let
  "divrem/gcd_right"
  A = matrix_ring(QQ, 2)
  Ax, x = A[:x]
  f = A([1 1; 0 0]) * A([1 2; 3 4]) * x
  g = A([1 2; 3 4]) * x
  q, r = Hecke.divrem_right(f, g)
  @test f == q * g + r
  @test is_zero(r)
  h = Hecke.gcd_right(f, g)
  @test is_zero(Hecke.divrem_right(f, h)[2])
  @test is_zero(Hecke.divrem_right(g, h)[2])
end

let
  Q = Hecke.QuaternionAlgebra(QQ, QQ(-1), QQ(-1))
  o, i, j, k = basis(Q)
  Qx, x = Q[:x]
  f = i * x^2 + j * x
  g = i * x
  @test divexact_right(f, g) == x + k
  @test (x + k) * g == f
  @test divexact_left(f, g) == x - k
  @test g * (x - k) == f

  f = (x + i)*(x + j)
  g = Hecke.gcd_right(f, (x + j))
  @test degree(g) == 1
  @test divexact_right(f, g) * g  == f
  f = (x + j)*(x + i)
  g = Hecke.gcd_right(f, (x + j))
  @test degree(g) == 0
end

let
  Qx, x = QQ[:x]
  g = numerator(x)
  @test g == gen(parent(g)) && g isa ZZPolyRingElem
end

let
  for R in (ZZ, QQ)
    _, x = R[:x]
    set_precision!(Balls, 1000) do
      rt = roots(real_field(), x^2 - 2)
      @test all(p -> Hecke.radiuslttwopower(p, -1000), rt)

      rt = roots(complex_field(), x^2 + 2)
      @test all(p -> Hecke.radiuslttwopower(p, -1000), rt)
    end
  end
end

@testset "arb_trim" begin
  RR = ArbField(200)
  x = RR(1)//3 + RR("0 +/- 1e-10")
  y = Hecke.arb_trim(x)
  @test contains(y, x)
  @test precision(parent(y)) < 200
  @test isone(Hecke.arb_trim(RR(1)))
end

@testset "Polynomial CRT idempotents" begin
  # Check the congruence matrix and the exact sum for three comaximal ideals.
  R, x = QQ[:x]
  moduli = [x^2, x - 1, x + 1]
  ideals = [ideal(R, m) for m in moduli]
  weights = idempotents(ideals)
  @test sum(weights) == one(R)
  for i in eachindex(weights), j in eachindex(moduli)
    @test rem(weights[i], moduli[j]) == R(Int(i == j))
  end
end

@testset "Polynomial CRT" begin
  # Recombine congruences through both the iterative and tree algorithms.
  for F in (QQ, Native.GF(17))
    R, x = F[:x]
    a = x^3 - 2*x + 1
    m, n = x^2, x - 1
    @test crt(rem(a, m), m, rem(a, n), n) == rem(a, m*n)
    @test Hecke.crt_iterative([a], [x]) == a
    for k in (3, 4, 15, 16)
      moduli = [x - i for i in 1:k]
      residues = [rem(a, f) for f in moduli]
      expected = rem(a, prod(moduli))
      @test Hecke.crt_iterative(residues, moduli) == expected
      @test Hecke.crt_tree(residues, moduli) == expected
    end
  end
end
