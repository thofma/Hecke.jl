# Integral closure retains the relative field and accepts native base orders.
@testset "Relative integral closure" begin
  K, _ = quadratic_field(-5)
  _, x = polynomial_ring(K, "x")
  L, _ = number_field(x^2 - 2, "b")
  for R in (maximal_order(K), maximal_order(Hecke.GenOrd(ZZ, K)))
    S = @inferred integral_closure(R, L)
    @test Hecke.field(S) === L
    @test is_maximal(S)
  end
  Q, _ = quadratic_field(2)
  @test_throws ArgumentError integral_closure(maximal_order(Q), L)
end

@testset "NumFieldOrder" begin
  x = polynomial_ring(QQ, "x", cached = false)[2]
  K, a = number_field(x^2+1, check = false, cached = false)
  Kns, gKns = number_field([x^2+1], check = false, cached = false)
  Kt, t = polynomial_ring(K, "t", cached = false)
  L, b = number_field(t^2+3, "b", cached = false, check = false)
  Lns, gLns = number_field([t^2+3], cached = false, check = false)

  OK = maximal_order(K)
  @inferred Hecke.nf(OK)
  @test is_simple(OK)
  @test is_commutative(OK)
  @test @inferred is_equation_order(OK)
  @test @inferred is_maximal(OK)
  @test 2 == @inferred degree(OK)
  @test 2 == @inferred absolute_degree(OK)
  BOK = absolute_basis(OK)
  @test (@inferred discriminant(BOK)) == (@inferred discriminant(OK))
  @test (@inferred signature(OK)) == (0, 1)
  @test (@inferred discriminant(OK, QQ)) == discriminant(OK)

  OKns = maximal_order(Kns)
  @inferred Hecke.nf(OKns)
  @test !is_simple(OKns)
  @test is_commutative(OKns)
  @test @inferred !is_equation_order(OKns)
  @test @inferred is_maximal(OKns)
  @test 2 == @inferred degree(OKns)
  @test 2 == @inferred absolute_degree(OKns)
  BOKns = absolute_basis(OKns)
  @test (@inferred discriminant(BOKns)) == (@inferred discriminant(OKns))
  @test (@inferred signature(OKns)) == (0, 1)
  @test (@inferred discriminant(OKns, QQ)) == discriminant(OKns)

  OL = maximal_order(L)
  @inferred Hecke.nf(OL)
  @test is_simple(OL)
  @test is_commutative(OL)
  @test @inferred !is_equation_order(OL)
  @test @inferred is_maximal(OL)
  @test 2 == @inferred degree(OL)
  @test 4 == @inferred absolute_degree(OL)
  BOL = absolute_basis(OL)
  @test numerator(det(trace_matrix(map(elem_in_nf, BOL)))) == @inferred absolute_discriminant(OL)
  @test (@inferred signature(OL)) == (0, 2)
  @test (@inferred discriminant(OL, QQ)) == absolute_discriminant(OL)

  OLns = maximal_order(Lns)
  @inferred Hecke.nf(OLns)
  @test !is_simple(OLns)
  @test is_commutative(OLns)
  @test @inferred !is_equation_order(OLns)
  @test @inferred is_maximal(OLns)
  @test 2 == @inferred degree(OLns)
  @test 4 == @inferred absolute_degree(OLns)
  BOLns = absolute_basis(OLns)
  @test numerator(det(trace_matrix(map(elem_in_nf, BOLns)))) == @inferred absolute_discriminant(OLns)
  @test (@inferred signature(OLns)) == (0, 2)
  @test (@inferred discriminant(OLns, QQ)) == absolute_discriminant(OLns)

end

@testset "RelResidueField" begin
  Qs, s = QQ["s"]
  K,a = number_field(s^4+s+1, "a")
  Kt, t = K["t"]
  E, b = number_field(t^2-a*t+1,"b")
  Eu, u = E["u"]
  L, c = number_field(u^3-7, "c")
  OK = maximal_order(K)
  OE = maximal_order(E)
  OL = maximal_order(L)
  p = prime_decomposition(OK, 11)[1][1]
  P = prime_decomposition(OE,p)[1][1]
  PP = prime_decomposition(OL, P)[1][1]
  FL, projL = relative_residue_field(OL, PP)
  @test (@inferred kernel(projL)) === PP
  mL = extend(projL, L)

  e,f = PP.splitting_type
  @test degree(defining_polynomial(FL)) == f
  e,f = P.splitting_type
  @test degree(defining_polynomial(base_field(FL))) == f
  e, f = p.splitting_type
  @test degree(defining_polynomial(base_field(base_field(FL)))) == f

  @test domain(projL.map_subfield) === OE
  @test mL(gen(L)//2) == gen(FL)//2
  @test characteristic(Hecke.prime_field(FL)) == 11

  K,a = rationals_as_number_field()
  Kt, t = K["t"]
  E,b = number_field(t^4-5*t^3-6*t^2+5*t+1,"b")
  OK = maximal_order(K)
  OE = maximal_order(E)
  p = prime_decomposition(OK, 2)[1][1]
  P = prime_decomposition(OE, p)[1][1]
  @test is_index_divisor(OE, p)
  FE, projE = relative_residue_field(OE, P)
  @test (@inferred kernel(projE)) === P
  _, f = P.splitting_type
  @test degree(defining_polynomial(FE)) == f
  mE = extend(projE, E)
  @test !iszero(mE(gen(E)))
  @test get_attribute(P, :rel_residue_field_map) !== nothing

end

@testset "Order" begin
  # extension
  k, _ = wildanger_field(3, 13)
  k, _ = normal_closure(k)
  G, mG = automorphism_group(k)
  gs = [mG(x)(gen(k)) for x = gens(G)]
  o = extend(equation_order(k), gs)
  @test discriminant(o) == -210517451702272
  push!(gs, gen(k))
  oo = order(gs)
  @test o == oo

  Qx, x = QQ["x"]
  K, a = quadratic_field(5)
  R = order(K, [10*a])
  @test extend(R, [a]) == equation_order(K)
  @test extend(R, []) == R
  @test extend(R, [1//2 + a//2]) == maximal_order(K)
  @test extend(maximal_order(R), [a]) == maximal_order(R)

  K, a = number_field(x, "a")
  @test order(K, [1]) == equation_order(K)
  @test order(K, []) == equation_order(K)

  K, a = number_field(x^4 - 10*x^2 + 1, "a")
  x = 1//2*a^3 - 9//2*a # sqrt(2)
  y = 1//2*a^3 - 11//2*a # sqrt(3)
  O = order(K, [x, y, x*y])
  @test O == order(K, [x, y])
  @test O == order(K, [x, y], check = false)
  z = 1//4*a^3 + 1//4*a^2 + 3//4*a + 3//4
  OO = Hecke._order(K, [z], extends = O)
  @test is_maximal(OO)
  @test_throws ErrorException order(K, [x])
end


@testset "Order - Misc" begin
  k, a = cyclotomic_field(11)
  zk = maximal_order(k)
  lp = prime_ideals_over(zk, 23)
  p1 = lp[1]
  p2 = lp[2]
  p1.gen_two *= zk(a+1)
  p2.gen_two *= zk(a+1)

  @test p1 != p2
end

let # extend_easy for bad polynomials
  Qx, x = QQ[:x]
  f = x^2 - 1//47
  k, _ = number_field(f; cached = false)
  ok = maximal_order(k)
  lp = prime_ideals_over(ok, 11)
  F, mF = Hecke.ResidueFieldSmallDegree1(ok, lp[1])
  mFF = Hecke.extend_easy(mF, k)
  @test is_zero(mFF(k(uniformizer(lp[1]))))
  @test !is_zero(mFF(k(uniformizer(lp[2]))))
  for i in 1:10
    a = rand(ok, -2:2)
    @test mF(a) == mFF(k(a))
    @test mFF(k(a)//3) == mF(a) * inv(F(3))
  end

  f = 8*x^3 + 4*x^2 - 1//3*x-1
  k, _ = number_field(f; cached = false)
  ok = maximal_order(k)
  lp = prime_ideals_over(ok, 17)
  P = only(P for P in lp if degree(P) == 1)
  Q = only(P for P in lp if degree(P) != 1)
  F, mF = Hecke.ResidueFieldSmallDegree1(ok, P)
  mFF = Hecke.extend_easy(mF, k)
  @test is_zero(mFF(k(uniformizer(P))))
  @test !is_zero(mFF(k(uniformizer(Q))))
  for i in 1:10
    a = rand(ok, -2:2)
    @test mF(a) == mFF(k(a))
    @test mFF(k(a)//3) == mF(a) * inv(F(3))
  end
end

let # extend_easy for a degree one prime over a large p
  Qx, x = QQ[:x]
  k, a = number_field(x^3 + 2; cached = false)
  ok = maximal_order(k)
  p = ZZ(2)^70 + 25
  P = only(P for P in prime_ideals_over(ok, p) if degree(P) == 1)
  F, h = Hecke._residue_field_nonindex_divisor_helper(k.pol, Qx(P.gen_two.elem_in_nf), p, Val(true))
  mF = Hecke.Mor(ok, F, h)
  @test mF isa Hecke.NfOrdToGFFmpzMor
  mFF = Hecke.extend_easy(mF, k)
  for i in 1:10
    b = rand(ok, -2:2)
    @test mF(b) == mFF(k(b))
    @test mFF(k(b)//3) == mF(b) * inv(F(3))
  end
  b = a + 1
  @test image(mFF, FacElem(Dict(b => ZZ(3), a => ZZ(-2)))) == mF(ok(b))^3 * mF(ok(a))^-2
end

@testset "Misc-subsets" begin
  #without 
  # a=[314721,x^4-x^3-46*x^2-47*x+2209]
  # bnd=ZZ(10)^11
  # k, _ = number_field(a[2]; cached = false, check = false)
  # L = abelian_extensions(k, [2], bnd, signatures = [(2,3)])
  #will encounter an infinite recursion in subsets (Malle)

  @test_throws ArgumentError subsets(3, -1)
  @test_throws ArgumentError subsets(-3, 1)
  @test_throws ArgumentError subsets(-3, -1)
  @test length(subsets(3, 3)) == 1
  @test length(subsets(3, 2)) == 3
  @test length(subsets(3, 4)) == 0
end

@testset "Misc-rcf(QQ)" begin
  G = Hecke.ray_class_groupQQ(maximal_order(rationals_as_number_field()[1]), 100, false, 0)[1]
  @test order(G) == 20

  G = Hecke.ray_class_groupQQ(maximal_order(rationals_as_number_field()[1]), 100, true, 0)[1]
  @test order(G) == 40
end

let # rand and uniformizer for prime ideals of a non-simple field
  Qx, x = QQ[:x]
  K, = number_field([x^2 - 2, x^2 - 3])
  OK = maximal_order(K)
  for p in [2, 3], (P, _) in prime_decomposition(OK, p)
    @test rand(P, 5) in P
    Q = ideal(OK, basis_matrix(P))
    @test is_prime(Q)
    @test valuation(uniformizer(Q), P) == 1
  end
end
