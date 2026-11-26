@testset "Order construction and delegation" begin
  for (R, K, p) in algebra_order_test_rings()
    @testset "Orders over $R" begin
      A = matrix_algebra(K, 2)
      L = lattice(A, R, basis(A))
      @test @inferred Hecke.defines_order(L)
      O = @inferred AlgebraOrders.order(L)
      @test typeof(O) === AlgebraOrders.AssociativeAlgebraOrder{typeof(R), Hecke._ring_type(R), typeof(A)}
      @test Hecke.order_type(L) === typeof(O)
      @test base_ring_type(typeof(O)) === typeof(R)
      @test Hecke.algebra_type(typeof(O)) === typeof(A)
      @test algebra(O) === A
      @test base_ring(O) === R
      @test (@inferred Hecke.underlying_module(O, R)) === Hecke.underlying_module(O)
      @test_throws ArgumentError Hecke.underlying_module(O, QQ)
      @test Hecke.rank(O) == Hecke.ambient_rank(O) == degree(O) == dim(A)
      @test Hecke.is_full_lattice(O) && Hecke.is_full_rank(O)
      @test characteristic(O) == characteristic(K)
      @test !is_commutative(O)
      @test !iszero(O)
      @test sprint(show, O) isa String

      B = basis_matrix(O)
      @test B == basis_matrix(L)
      @test basis_matrix(O; copy = false) === basis_matrix(L; copy = false)
      @test AlgebraOrders.order(A, R, B) == O
      @test AlgebraOrders.order(A, R, Hecke.underlying_module(L)) == O
      @test AlgebraOrders.order(A, R, basis(A)) == O
      @test AlgebraOrders.order(A, R, vcat(basis(A), basis(A))) == O
      @test AlgebraOrders.order(A, R, identity_matrix(K, dim(A)); is_basis_matrix = true) == O
      @test Hecke.element.(Hecke.pseudo_basis(O)) == Hecke.element.(Hecke.pseudo_basis(L))
      @test Hecke.fractional_ideal.(Hecke.pseudo_basis(O)) == Hecke.fractional_ideal.(Hecke.pseudo_basis(L))
      C = @inferred basis_matrix_inverse(O)
      @test C == identity_matrix(K, dim(A))
      C[1, 1] = K(99)
      @test basis_matrix_inverse(O)[1, 1] == one(K)
      @test basis_matrix_inverse(O; copy = false) === basis_matrix_inverse(Hecke.underlying_module(O))

      b = @inferred basis(O)
      @test all(x -> parent(x) === O, b)
      @test Hecke.elem_in_algebra.(b) == basis(L)
      @test basis(O; copy = false) === basis(O; copy = false)
      @test basis(O; copy = false) !== b
      @test basis(O; copy = false)[1] === b[1]
      b[1] = zero(O)
      @test !iszero(basis(O; copy = false)[1])
      @test basis(O, A) == Hecke.basis_alg(O) == basis(L)
      @test Hecke.module_index(O, O) == ideal(R, one(R))
      U = identity_matrix(K, dim(A))
      U[1, 2] = one(K)
      OO = AlgebraOrders.order(A, R, U; is_basis_matrix = true)
      @test OO == O
      @test hash(OO) == hash(O)
      @test length(Set([OO, O])) == 1
      @test_throws ArgumentError basis(O, matrix_algebra(K, 2))

      D = A(K[p 0; 0 1])
      OO = AlgebraOrders.order(D*L*inv(D))
      N = intersect(O, OO)
      @test issubset(N, O) && issubset(N, OO)
      @test AlgebraOrders.underlying_lattice(N) == intersect(L, AlgebraOrders.underlying_lattice(OO))
      @test Hecke.defines_order(AlgebraOrders.underlying_lattice(N))
      @test one(A) in O
      @test Hecke.is_compatible(O, OO)
      @test O == AlgebraOrders.order(L; check = false)

      for M in (Hecke.zero_lattice(A, R), lattice(A, R, basis(A)[1:2]), p*L, inv(p)*L)
        @test !Hecke.defines_order(M)
        @test_throws ArgumentError AlgebraOrders.order(M)
      end

      A2 = matrix_algebra(K, 2)
      OO = AlgebraOrders.order(A2, R, basis(A2))
      @test !Hecke.is_compatible(O, OO)
      @test O != OO
      @test_throws ArgumentError one(A2) in O
      @test_throws ArgumentError issubset(O, OO)
      @test_throws ArgumentError intersect(O, OO)
    end
  end

  A = StructureConstantAlgebra(QQ, reshape(QQFieldElem[0], 1, 1, 1))
  @test !Hecke.defines_order(lattice(A, ZZ, basis(A)))

  A = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  OO = Hecke.order(A, ZZ, identity_matrix(QQ, dim(A)))
  @test OO isa Hecke.AlgAssAbsOrd
  @test !(O isa Hecke.AlgAssAbsOrd)
  @test basis_matrix(OO) == basis_matrix(O)
  @test first(Hecke.defines_order(A, ZZ, basis_matrix(O)))
end

@testset "Zero-dimensional orders" begin
  for (R, K, _) in algebra_order_test_rings()
    A = zero_algebra(K)
    L = Hecke.zero_lattice(A, R)
    @test Hecke.defines_order(L)
    O = AlgebraOrders.order(L)
    @test iszero(O)
    @test degree(O) == 0
    @test iszero(O()) && isone(O())
    @test one(O) == zero(O)
    @test isempty(coordinates(O()))
    @test one(O)*zero(O) == zero(O)
    @test is_unit(zero(O))
    @test inv(zero(O)) == zero(O)
  end
end

# Order preimages and centers retain coefficient data and compatible ambients.
@testset "Preimages of orders under algebra morphisms" begin
  function test_order_preimage(O, expected, f, p)
    A, B = domain(f), codomain(f)
    R, K = base_ring(O), base_ring(B)
    P = @inferred preimage(f, O)
    @test P == expected
    @test algebra(P) === A && base_ring(P) === R
    @test degree(P) == dim(A) && rank(P) == dim(A)
    @test one(A) in P
    @test Hecke.defines_order(AlgebraOrders.underlying_lattice(P))
    M = Hecke._preimage(f, Hecke.underlying_module(O))
    @test Hecke.underlying_module(P) == M
    @test Hecke.overstructure(M) === A
    @test Hecke.overring(M) === K && Hecke.ring(M) === R
    e = basis(A)[2]
    for x in (zero(A), one(A), e, p*e, inv(p)*e,
                one(A) + p*e, inv(p)*one(A) + e)
      @test (x in P) == (f(x) in O)
    end
    @test preimage(Hecke.id_hom(B), O) == O

    C, inclusion = center(B)
    Z = @inferred preimage(inclusion, O)
    @test algebra(Z) === C && base_ring(Z) === R
    @test Z == AlgebraOrders.order(C, R, [one(C)])
    @test one(C) in Z
    @test Hecke.defines_order(AlgebraOrders.underlying_lattice(Z))
    ZS, iota = @inferred center(O)
    @test ZS == Z
    @test iota isa Hecke.AssociativeAlgebraOrderMap
    @test domain(iota) === ZS && codomain(iota) === O
    @test algebra(ZS) === C && algebra(codomain(iota)) === B
    @test base_ring(ZS) === R
    @test center(O)[1] === ZS && center(O)[2] === iota
    @test is_injective(iota) && iota(one(ZS)) == one(O)
    @test preimage(iota, one(O)) == one(ZS)
    ZP, iotaP = @inferred center(P)
    @test ZP == P
    @test domain(iotaP) === ZP && codomain(iotaP) === P
    @test center(P)[1] === ZP && center(P)[2] === iotaP
    @test iotaP(one(ZP)) == one(P)
    D = B(K[p 0; 0 1])
    conjugation = hom(B, B, [D*b*inv(D) for b in basis(B)])
    Q = preimage(conjugation, O)
    @test AlgebraOrders.underlying_lattice(Q) ==
          inv(D)*AlgebraOrders.underlying_lattice(O)*D

    other = matrix_algebra(K, 2)
    OO = AlgebraOrders.order(other, R, basis(other))
    @test_throws ArgumentError preimage(f, OO)
    scalar = matrix_algebra(K, 1)
    e11 = B(K[1 0; 0 0])
    corner = hom(scalar, B, [e11])
    @test corner(one(scalar)) in O
    @test_throws ArgumentError preimage(corner, O)
    projection = hom(A, scalar, [one(scalar), zero(scalar)])
    @test projection(one(A)) == one(scalar)
    scalar_order = AlgebraOrders.order(scalar, R, basis(scalar))
    @test_throws ArgumentError preimage(projection, scalar_order)
    D0 = zero_algebra(K)
    @test_throws ArgumentError preimage(
      hom(D0, B, zero_matrix(K, 0, dim(B))), O)
    ZO = AlgebraOrders.order(Hecke.zero_lattice(D0, R))
    @test preimage(Hecke.id_hom(D0), ZO) == ZO
    ZZ, iota0 = @inferred center(ZO)
    @test ZZ == ZO
    @test domain(iota0) === ZZ && codomain(iota0) === ZO
    @test iota0(one(ZZ)) == one(ZO)
  end

  for (R, K, p) in algebra_order_test_rings()
    Kt, t = polynomial_ring(K, "t")
    A = associative_algebra(t^2)
    B = matrix_algebra(K, 2)
    e11, e12 = B(K[1 0; 0 0]), B(K[0 1; 0 0])
    e21, e22 = B(K[0 0; 1 0]), B(K[0 0; 0 1])
    O = AlgebraOrders.order(B, R, [e11, p*e12, inv(p)*e21, e22])
    expected = AlgebraOrders.order(A, R, [one(A), p*basis(A)[2]])
    test_order_preimage(O, expected, hom(A, B, [one(B), e12]), p)
  end

  for (R, K, I, p) in algebra_order_dedekind_test_rings()
    U = fractional_ideal(ideal(R, one(R)))
    Kt, t = polynomial_ring(K, "t")
    A = associative_algebra(t^2)
    B = matrix_algebra(K, 2)
    e11, e12 = B(K[1 0; 0 0]), B(K[0 1; 0 0])
    e21, e22 = B(K[0 0; 1 0]), B(K[0 0; 0 1])
    O = AlgebraOrders.order(lattice(B, R,
          [Hecke._pseudo_element(e11, U), Hecke._pseudo_element(e12, I),
           Hecke._pseudo_element(e21, inv(I)), Hecke._pseudo_element(e22, U)]))
    expected = AlgebraOrders.order(lattice(A, R,
          [Hecke._pseudo_element(one(A), U),
           Hecke._pseudo_element(basis(A)[2], I)]))
    test_order_preimage(O, expected, hom(A, B, [one(B), e12]), p)
  end
end

# Dedekind orders expose pseudo-basis data through explicit accessors.
@testset "Dedekind order accessors" begin
  for (R, K, _, _) in algebra_order_dedekind_test_rings()
    A = matrix_algebra(K, 1)
    O = AlgebraOrders.order(A, R, [one(A)])
    x = one(O)
    @test_throws ArgumentError basis_matrix(O)
    @test_throws ArgumentError coordinates(x)
    P = basis_pmatrix(O)
    @test P == basis_pmatrix(AlgebraOrders.underlying_lattice(O))
    @test pseudo_coordinates(x)*matrix(P) == Hecke.ambient_coordinates(x)
    @test all(c -> c in only(coefficient_ideals(P)), pseudo_coordinates(x))
    copyP = basis_pmatrix(O)
    matrix(copyP)[1, 1] += one(K)
    @test basis_pmatrix(O) == P
  end
end

# Construct orders from multiplication constants and the ambient identity.
@testset "Initial order from an algebra" begin
  rings = (algebra_order_test_rings()...,
           ((R, K, p) for (R, K, _, p) in algebra_order_dedekind_test_rings())...)
  for (R, K, p) in rings
    _, y = polynomial_ring(K, :y)
    A = associative_algebra(y^2 - inv(p)*y)
    @test !Hecke.defines_order(lattice(A, R, basis(A)))
    O = AlgebraOrders.any_order(A, R)
    @test O == AlgebraOrders.order(A, R, [one(A), p*basis(A)[2]])
    @test algebra(O) === A && base_ring(O) === R
    @test Hecke.defines_order(AlgebraOrders.underlying_lattice(O))
    @test iszero(AlgebraOrders.any_order(zero_algebra(K), R))
  end

  R, K, _ = algebra_order_test_rings()[2]
  G = group_algebra(K, FinGenAbGroup([2]); cached = false)
  @test AlgebraOrders.any_order(G, R) ==
        AlgebraOrders.order(G, R, basis(G))

  A = StructureConstantAlgebra(QQ, reshape([QQ(2)], 1, 1, 1), [QQ(1//2)])
  O = AlgebraOrders.any_order(A, ZZ)
  @test O == AlgebraOrders.order(A, ZZ, [one(A)])
  @test maximal_order(O) === O
  @test any_order(A, ZZ) isa Hecke.AlgAssAbsOrd

  _, y = polynomial_ring(QQ, :y)
  A = associative_algebra(y^2 - QQ(1//6)*y - QQ(1//4))
  @test AlgebraOrders.any_order(A, ZZ) ==
        AlgebraOrders.order(A, ZZ, [one(A), 12*basis(A)[2]])

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = ideal(R, 2, R(1 + a))
  @test !is_principal(P)
  _, y = polynomial_ring(K, :y)
  A = associative_algebra(y^2 - K(1//3)*y - (1 + a)/2)
  L = lattice(A, R, pseudo_matrix(R, identity_matrix(K, 2),
             fractional_ideal.([ideal(R, one(R)), 3*P])))
  @test AlgebraOrders.any_order(A, R) == AlgebraOrders.order(L)
end
