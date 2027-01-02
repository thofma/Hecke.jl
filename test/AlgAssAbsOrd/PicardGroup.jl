function test_disc_log_picard(P::FinGenAbGroup, mP::Hecke.MapPicardGrp, O::Hecke.AlgAssAbsOrd)
  for i = 1:5
    I = ideal(O, rand(O, 10))
    while !is_invertible(I)[1]
      I = ideal(O, rand(O, 10))
    end
    if !iszero(mP\I)
      return false
    end
  end

  if ngens(P) == 0
    return true
  end

  for i = 1:3
    c = rand(1:10, ngens(P))
    p = P(c)
    I1 = mP(p)
    I2 = mP(P[1])^c[1]
    for j = 2:ngens(P)
      I2 *= mP(P[j])^c[j]
    end
    if mP\I1 != mP\I2 || mP\I1 != p
      return false
    end
  end
  return true
end

@testset "Picard group of maximal orders of algebras" begin

  Qx, x = QQ["x"]
  f = x^3 - 10x^2 - 3x - 2
  g = x^2 - 9x + 1
  A = StructureConstantAlgebra(f*g)
  O = maximal_order(A)
  P, mP = picard_group(O)
  @test is_snf(P)
  @test P.snf == ZZRingElem[ 2 ]
  @test test_disc_log_picard(P, mP, O)
  I = mP(P[1])
  @test_throws ErrorException principal_generator(I)
  I2 = I^2
  a = Hecke.principal_generator(I2)
  @test I2 == ideal(O, a)
  b = Hecke._principal_generator_fac_elem(I2)
  @test I2 == ideal(O, O(evaluate(b)))

  # principal generators 1 mod m, for a non-principal and a principal ideal
  m = 1*O
  fl, g = Hecke.has_principal_generator_1_mod_m(I, m)
  @test !fl
  @test g isa FacElem{elem_type(A)}
  fl, g = Hecke.has_principal_generator_1_mod_m(I2, m)
  @test fl
  @test I2 == ideal(O, O(evaluate(g)))
end

@testset "Picard group of non maximal orders of algebras" begin

  G = abelian_group([2, 3])
  A = GroupAlgebra(QQ, G)
  O = order(A, basis(A))
  P, mP = picard_group(O)
  @test is_snf(P)
  @test ngens(P) == 0
  @test mP\ideal(O, one(O)) in P

  # To make sure it also works with StructureConstantAlgebra
  B, mB = StructureConstantAlgebra(A)
  O = order(B, basis(B))
  P, mP = picard_group(O)
  @test is_snf(P)
  @test ngens(P) == 0
  @test mP\ideal(O, one(O)) in P

  # A lift from (O/F)^* may be zero in components on which F is the unit ideal.
  b1 = zero_matrix(QQ, 6, 6)
  b1[1, 1] = 1
  b2 = identity_matrix(QQ, 6)
  b2[1, 1] = 0
  b3 = matrix(QQ, [0  0  0  0  0  0;
                   0  0  1 -1 -1  1;
                   0  0 -1  0  0  0;
                   0 -1 -1  0  1 -1;
                   0 -1 -1  1  0 -1;
                   0  2  2 -2 -2  1])
  A = matrix_algebra(QQ, [b1, b2, b3])
  O = order(A, [b1, b2, b3])
  @test !is_maximal(O)
  P, mP = picard_group(O)
  @test elementary_divisors(P) == ZZRingElem[2]
  @test mP\ideal(O, one(O)) == zero(P)
  @test mP\(mP(P[1])) == P[1]

  G = abelian_group([3, 3])
  A = GroupAlgebra(QQ, G)
  O = order(A, basis(A))
  P, mP = picard_group(O)
  @test is_snf(P)
  @test P.snf == ZZRingElem[ 3 ]
  @test test_disc_log_picard(P, mP, O)

  Qx, x = QQ["x"]
  f = x^3 - 10x^2 - 3x - 2
  g = x^2 - 9x + 1
  A = StructureConstantAlgebra(f*g)
  O = order(A, basis(A))
  P, mP = picard_group(O, true)
  @test is_snf(P)
  @test P.snf == ZZRingElem[ 2 ]
  @test test_disc_log_picard(P, mP, O)
  I = mP(P[1])
  @test_throws ErrorException principal_generator(I)
  I2 = I^2
  a = principal_generator(I2)
  @test I2 == ideal(O, a)
  I = ideal(O, 7*one(O)) # not coprime to the conductor of O in the maximal order
  a = principal_generator(I)
  @test I == ideal(O, a)
  # Test the refined discrete logarithm
  @test isdefined(mP, :betas)
  I = rand(O, -5:5)*mP(P[1])
  r, p = Hecke.refined_disc_log_picard_group(I, mP)
  @test evaluate(r)*mP(P[1]) == I
  @test p == P[1]
end

@testset "Unit groups of orders of algebras" begin

  Qx, x = QQ["x"]
  f = x^3 - 12*x^2 - 6324*x + 459510
  K, a = number_field(f, "a", cached = false)
  OK = equation_order(K)
  UK, mUK = unit_group(OK)

  A = StructureConstantAlgebra(f)
  OA = order(A, basis(A))
  UA, mUA = unit_group(OA)
  @test is_snf(UA)
  @test UA.snf == ZZRingElem[ 2, 0 ]
  G, GtoUK = sub(UK, [ mUK\OK(K(coefficients(elem_in_algebra(mUA(UA[i]), copy = false), copy = false))) for i = 1:ngens(UA) ])
  for i = 1:ngens(UK)
    @test has_preimage_with_preimage(GtoUK, UK[i])[1]
  end

  A = StructureConstantAlgebra(x * (x^2 - 113000))
  O = order(A, basis(A), cached = false)
  U, mU = unit_group(O)
  UU, mUU = unit_group_fac_elem(O)
  u = mUU(UU[2])
  @test abs(norm(evaluate(u))) == 1
  @test evaluate(u) in O
  @test is_trivial(quo(U, [mU\(O(evaluate(mUU(u)))) for u in gens(UU)])[1])

  # GRH keyword argument (issue #2242)
  UU2, mUU2 = unit_group_fac_elem(O; GRH = false)
  @test is_trivial(quo(U, [mU\(O(evaluate(mUU2(u)))) for u in gens(UU2)])[1])

  # unit_group_fac_elem should work regardless of basis order (issue #2242)
  bs = [
    matrix(QQ, [0 599 0; 0 6 0; 0 -168 0]),
    identity_matrix(QQ, 3),
  ]
  A2 = matrix_algebra(QQ, bs)
  O2 = order(A2, bs)
  UU3, mUU3 = unit_group_fac_elem(O2)
  @test !is_trivial(UU3)
end

@testset "Projection of factored elements" begin
  # The distinct bases 2 and 2 + z have the same image at z = 0.
  _, t = polynomial_ring(QQ, "t")
  A = StructureConstantAlgebra(t * (t - 1))
  z = A[2]
  f = only(f for (_, f) in Hecke.as_number_fields(A) if iszero(f(z)))
  a = FacElem(2 * one(A))
  b = FacElem(2 * one(A) + z)

  x = a * b
  @test evaluate(Hecke._image_fac_elem(f, x)) == f(evaluate(x))

  x = div(a, b)
  y = Hecke._image_fac_elem(f, x)
  @test isempty(y)
  @test evaluate(y) == f(evaluate(x))

  @test evaluate(Hecke._image_fac_elem(f, a^0)) == one(codomain(f))

  _, mU = unit_group_fac_elem(maximal_order(A))
  u = FacElem(-one(A)) * FacElem(2 * z - one(A))
  @test evaluate(mU(mU \ u)) == evaluate(u)
end

@testset "Unit generators of non maximal algebra orders" begin
  Qx, x = QQ["x"]
  A = StructureConstantAlgebra((x^2 - 5)*(x^2 - 13))
  O = order(A, basis(A))
  @test !is_maximal(O)

  U, mU = unit_group(O)
  @test is_snf(U)
  @test elementary_divisors(U) == ZZRingElem[2, 0, 0]
  @test mU(U[1]) == -one(O)
  for u in [zero(U), gens(U)..., U([1, -2, 3]), U([0, 2, -3])]
    @test mU\mU(u) == u
    @test mU\mU(-u) == -u
    @test mU(u)*mU(-u) == one(O)
  end

  # The maximal-order group has two torsion generators as well as two free ones.
  OK = maximal_order(O)
  G, mG = unit_group(OK)
  c = [mG\OK(elem_in_algebra(mU(u))) for u in gens(U)]
  @test order(quo(G, c)[1]) == 144

  UU, mUU = unit_group_fac_elem(O)
  @test is_snf(UU)
  @test is_isomorphic(UU, U)
  c = FinGenAbGroupElem[]
  for u in gens(UU)
    b = evaluate(mUU(u))
    @test b in O
    @test inv(b) in O
    v = mU\O(b)
    @test mU(v) == O(b)
    @test mU\O(inv(b)) == -v
    push!(c, v)
  end
  @test is_trivial(quo(U, c)[1])
end
