@testset "Unramified extension" begin
    Qx,x = QQ["x"]
    f = Qx([1, 8, -40, -46, 110, 71, -113, -43, 54, 11, -12, -1, 1])
    L = number_field(f)[1]
    P = prime_decomposition(maximal_order(L),7)[1][1]
    lp, mp = Hecke.completion(L,P, 128) # the default of 6 is too small
    Qy,y = polynomial_ring(lp,"y")
    f, mf = residue_field(lp)
    N = Hecke.unramified_extension(y^3+preimage(mf,(gen(f)))+4)[1]
    F, mF = residue_field(N)
    @test order(F) == 7^6
    G, mG = automorphism_group(N)
    @test order(G) == 3
    @test mG(G[1]^2) == mG(G[1])^2
    b = rand(f)
    @test norm(Hecke.norm_equation(F, b)) == b
    for i = 1:3
        c = 1+uniformizer(lp)^i
        chk = norm(Hecke.norm_equation_unramified(N, c))*c^-1 -1
        @test iszero(chk) || Int(ee*valuation(chk)) >= precision(c)
    end
    n = Int(ceil(absolute_ramification_index(lp)//(Int(prime(lp))-1)))+1
    l = base_field(lp)
    ee = absolute_ramification_index(l)
    for i = n:n+2
        c = 1+uniformizer(l)^i
        chk = norm(Hecke.norm_equation(lp, c))*c^-1 -1
        @test iszero(chk) || Int(ee*valuation(chk)) >= precision(c)
    end

end

@testset "AutomorphismGroup" begin
  Qx, x = QQ["x"]
  k, a = number_field(x^6+108)
  l2 = prime_decomposition(maximal_order(k), 2)
  k2, _ = Hecke.completion(k, l2[1][1], 120)

  G, mG = automorphism_group(k2, Hecke.absolute_base_field(k2))
  @test all([mG(x*y) == mG(x) * mG(y) for x = G for y = G])

end

@testset "LocalFundamentalClass Serre" begin
  Qx, x = QQ["x"]
  k, a = number_field(x^6+108)
  l2 = prime_decomposition(maximal_order(k), 2)
  k2, _ = Hecke.completion(k, l2[1][1], 120)

  G, mG = automorphism_group(k2, Hecke.absolute_base_field((k2)))

  z = Hecke.local_fundamental_class_serre(k2, Hecke.absolute_base_field((k2)))
  for g = G
    for h = G
      for k = G
        a = z(mG(g), mG(h*k))*z(mG(h), mG(k)) - mG(k)(z(mG(g), mG(h)))*z(mG(g*h), mG(k))
         @test iszero(a) || valuation(a) > 20
       end
     end
   end
end

@testset "Additive quotient of a local field tower" begin
  # Modulo the uniformizer, only the unramified generator survives.
  Q5 = padic_field(5; precision = 24)
  _, t = Q5[:t]
  K, a = eisenstein_extension(t^2 - 5, :a)
  _, s = K[:s]
  L, b = Hecke.unramified_extension(s^2 + 2, :b)
  pi = L(a)
  A, m = Hecke.additive_quotient(pi, 1)
  @test order(A) == 25
  @test iszero(preimage(m, pi))
  @test !iszero(preimage(m, b))
end

@testset "Unit group at low precision" begin
  # At precision one the principal-unit factor is trivial.
  K1, _ = qadic_field(5, 2; precision = 1, cached = false)
  K2, a = qadic_field(5, 2; precision = 2, cached = false)
  U1, m1 = Hecke.one_unit_group(K1)
  U2, m2 = Hecke.one_unit_group(K2)
  @test order(U1) == 1
  @test order(U2) == 25
  @test typeof(m1) === typeof(m2)

  for (K, x) in ((K1, one(K1)), (K2, one(K2) + 5*a))
    _, m = unit_group(K)
    @test m(preimage(m, x)) == x
  end
end

@testset "Principal-unit cutoff" begin
  # The ramification step must stop at level 3 even though e is 4.
  Q5 = padic_field(5; precision = 24, cached = false)
  _, t = Q5[:t]
  K, pi = eisenstein_extension(t^4 - 5)
  U, m = Hecke.one_unit_group(K, 3)
  @test order(U) == 25
  @test iszero(preimage(m, one(K) + pi^3))
end

@testset "Exact sequence with trivial kernel" begin
  # With a trivial kernel, the middle group is isomorphic to B.
  A = abelian_group(Int[])
  B = abelian_group([2])
  mA = Hecke.map_from_func(A, B, _ -> zero(B), _ -> zero(A))
  mB = Hecke.FinGenAbGroupHom(B)
  m = Hecke.exact_sequence(mA, mB, (+, *))
  @test order(domain(m)) == order(B)
  @test m(preimage(m, B[1])) == B[1]
end

@testset "Exact sequence with trivial quotient" begin
  # The quotient has no generators and one vacuous relation.
  A = abelian_group([2])
  B = abelian_group(zero_matrix(ZZ, 1, 0))
  mA = Hecke.FinGenAbGroupHom(A)
  mB = Hecke.map_from_func(B, A, _ -> zero(A), _ -> zero(B))
  m = Hecke.exact_sequence(mA, mB, (+, *))
  @test order(domain(m)) == order(A)
  @test m(preimage(m, A[1])) == A[1]
end

@testset "UnitGroup" begin
  Qx, x = QQ["x"]
  k, a = number_field(x^6+108)
  l2 = prime_decomposition(maximal_order(k), 2)
  k2, _ = Hecke.completion(k, l2[1][1], 120)

  U, mU = unit_group(k2)

  for i=1:10
    #numerical problems with gen[1] : there is valuation...
    u = sum(rand(-10:10)*x for x = gens(U)[2:end])
    @test u == preimage(mU, mU(u))
  end

  l5 = prime_decomposition(maximal_order(k), 5)
  k2, _ = Hecke.completion(k, l5[1][1], 12)

  U, mU = unit_group(k2)

  for i=1:10
    #numerical problems with gen[1] : there is valuation...
    u = sum(rand(-10:10)*x for x = gens(U)[2:end])
    @test u == preimage(mU, mU(u))
  end

  L = padic_field(3; precision = 10)
  U, mU = unit_group(L)
  a = U([rand(-2:10) for i=1:ngens(U)])
  b = U([rand(-2:10) for i=1:ngens(U)])
  c = mU(a+b) - mU(a)*mU(b)
  @test is_zero(c) || valuation(c) > 0
  @test preimage(mU, mU(a)) == a

  L, _ = qadic_field(3, 4; precision = 10)
  U, mU = unit_group(L)
  a = U([rand(-2:10) for i=1:ngens(U)])
  b = U([rand(-2:10) for i=1:ngens(U)])
  c = mU(a+b) - mU(a)*mU(b)
  @test is_zero(c) || valuation(c) > 0
  @test preimage(mU, mU(a)) == a

  L = padic_field(3; precision = 50)
  Lt, t = L[:t]
  f = 3*t+t^3
  f = divexact(f, t)(f(f))
  e, _ = eisenstein_extension(f)
  U, mU = unit_group(e)
  a = U(collect(0:ngens(U)-1))
  c = mU(a+a) - mU(a)*mU(a)
  @test is_zero(c) || valuation(c) > 0
  @test preimage(mU, mU(a)) == a
end


@testset "Misc FinField" begin
  k = GF(3)
  kt, t = k["t"]
  K = GF(3, 2)
  @test length(roots(K, t^2+t+2)) == 2
  @test length(basis(K, k)) == 2

  #= RelFinField seems to be a tad broken...
  E = Hecke.RelFinField(t^2+t+2, :a)
  @test length(roots(E, t^2+2*t+2)) == 2

  any_root(E, t^2+2*t+2)
  =#

  Hecke.frobenius_equation(1, gen(K)^2)
  Hecke.frobenius_equation(Hecke.ArtinSchreierSolveCtx(K, 1), gen(K)^2)
  c = gen(K)
  c = frobenius(c)-c
  Hecke.artin_schreier_equation(1, c)
  Hecke.artin_schreier_equation(Hecke.ArtinSchreierSolveCtx(K, 1), c)

  # frobenius_equation over fqPolyRepField, compared with FqField
  F, z = Native.finite_field(3, 2, "z")
  @test absolute_representation_matrix(z) == representation_matrix(z)
  c = z^4
  @test isone(norm(c))
  y = Hecke.frobenius_equation(1, c)
  @test !iszero(y)
  @test frobenius(y) == y*c
  G, w = finite_field(3, 2, "w")
  FtoG(t) = Int(coeff(t, 0)) + Int(coeff(t, 1))*w
  @test FtoG(z^2) == w^2
  yG = Hecke.frobenius_equation(1, w^4)
  @test frobenius(yG) == yG*w^4
  @test yG == FtoG(y) || yG == -FtoG(y)
end

@testset "Misc LocalField" begin
  K = qadic_field(3, 5, precision = 10)[1]
  k = padic_field(3, precision = 10)
  @test is_norm(K, k(3)) == false
  @test is_norm(K, k(3)^5) == true
  @test norm(norm_equation(K, k(4))) == k(4)

  @test length(coordinates(gen(K)^10, k)) == 5
end

@testset "LocalNorm" begin
  k, a = wildanger_field(3, 13)
  @test is_local_norm(k, norm(a+1)) == true

  K, b = radical_extension(2, a+1)
  @test is_local_norm(K, norm(b+a)) == true

  gaussian, _ = quadratic_field(-1)
  @test !is_local_norm(gaussian, QQ(1//3))
  @test is_local_norm(gaussian, QQ(1//9))

  cyclotomic_quartic, _ = cyclotomic_field(5)
  @test !is_local_norm(cyclotomic_quartic, QQ(1//3))
  @test is_local_norm(cyclotomic_quartic, QQ(1//81))
end

