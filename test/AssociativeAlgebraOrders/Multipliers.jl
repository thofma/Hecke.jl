@testset "Lattice multiplier orders" begin
  for (R, K, p) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    E = lattice(A, R, basis(A))
    D = A(K[p 0; 0 1])
    L = D*E
    Ol = @inferred left_order(L)
    Or = @inferred right_order(L)
    @test Ol isa AlgebraOrders.AssociativeAlgebraOrder
    @test Or isa AlgebraOrders.AssociativeAlgebraOrder
    @test Ol !== Or
    @test Ol != Or
    @test AlgebraOrders.underlying_lattice(Ol) == D*E*inv(D)
    @test AlgebraOrders.underlying_lattice(Or) == E
    @test issubset(AlgebraOrders.underlying_lattice(Ol)*L, L)
    @test issubset(L*AlgebraOrders.underlying_lattice(Or), L)
    @test left_order(inv(p)*L) == Ol
    @test right_order(inv(p)*L) == Or
    @test_throws ArgumentError left_order(lattice(A, R, basis(A)[1:2]))
    @test_throws ArgumentError right_order(Hecke.zero_lattice(A, R))

    Z = Hecke.zero_lattice(zero_algebra(K), R)
    @test left_order(Z) == right_order(Z)
    @test iszero(left_order(Z))
  end
end

# Central conductors are ideals in the cached center, including nonprincipal ones.
@testset "Central conductors" begin
  function test_central_conductor(O, S, expected, p)
    Z, iota = center(S)
    F = @inferred Hecke.central_conductor(O, S)
    @test F == expected
    @test base_ring(F) === Z
    @test algebra(F) === algebra(Z)
    @test rank(F) == dim(algebra(Z))
    @test is_left_ideal(F) && is_right_ideal(F)
    @test !isone(F)
    @test issubset(Hecke.coefficient_lattice(F),
                   AlgebraOrders.underlying_lattice(Z))
    for side in (:left, :right)
      I = conductor(O, S; side)
      @test preimage(iota, Hecke.coefficient_lattice(I)) ==
            Hecke.coefficient_lattice(F)
    end
    A, C = algebra(S), algebra(Z)
    _, ZtoA = center(A)
    K, R = base_ring(A), base_ring(S)
    for c in (zero(K), one(K), p, inv(p), p^2)
      z = c*one(C)
      x = ZtoA(z)
      @test (z in F) == all(b -> x*b in O, basis(A))
      @test (z in F) == all(b -> b*x in O, basis(A))
    end
    ZO, _ = center(O)
    @test ZO == Z
    @test algebra(ZO) === algebra(Z)
    @test isone(conductor(ZO, Z))
    @test isone(Hecke.central_conductor(S, S))
    @test base_ring(Hecke.central_conductor(S, S)) === Z
    @test isone(Hecke.central_conductor(O, O))
    @test_throws ArgumentError Hecke.central_conductor(S, O)
    other = matrix_algebra(K, 2)
    @test_throws ArgumentError Hecke.central_conductor(O,
      AlgebraOrders.order(other, R, basis(other)))
    zero_order = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    ZZ, iota0 = center(zero_order)
    F0 = Hecke.central_conductor(zero_order, zero_order)
    @test iszero(F0) && isone(F0)
    @test base_ring(F0) === ZZ && domain(iota0) === ZZ
  end

  function test_commutative_central_conductor(O, S, p)
    Z, iota = center(S)
    @test Z == S
    F = Hecke.central_conductor(O, S)
    @test F == twosided_ideal(Z, p*AlgebraOrders.underlying_lattice(Z))
    @test base_ring(F) === Z
    @test center(S)[1] === Z && center(S)[2] === iota
    @test Hecke.coefficient_lattice(F) ==
          preimage(iota, Hecke.coefficient_lattice(conductor(O, S)))
  end

  for (R, K, p) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    S = AlgebraOrders.order(A, R, basis(A))
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    O = AlgebraOrders.order(A, R, [e11, e12, p*e21, e22])
    Z, _ = center(S)
    expected = twosided_ideal(Z,
                 lattice(algebra(Z), R, [p*one(algebra(Z))]))
    test_central_conductor(O, S, expected, p)
    Kt, t = polynomial_ring(K, "t")
    B = associative_algebra(t^2)
    S = AlgebraOrders.order(B, R, basis(B))
    O = AlgebraOrders.order(B, R, [one(B), p*basis(B)[2]])
    test_commutative_central_conductor(O, S, p)
  end

  for (R, K, I, p) in algebra_order_dedekind_test_rings()
    U = fractional_ideal(ideal(R, one(R)))
    A = matrix_algebra(K, 2)
    S = AlgebraOrders.order(A, R, basis(A))
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    O = AlgebraOrders.order(lattice(A, R,
          [Hecke._pseudo_element(e11, U), Hecke._pseudo_element(e12, U),
           Hecke._pseudo_element(e21, I), Hecke._pseudo_element(e22, U)]))
    Z, _ = center(S)
    expected = twosided_ideal(Z, lattice(algebra(Z), R,
                 [Hecke._pseudo_element(one(algebra(Z)), I)]))
    test_central_conductor(O, S, expected, p)
    Kt, t = polynomial_ring(K, "t")
    B = associative_algebra(t^2)
    S = AlgebraOrders.order(lattice(B, R,
          [Hecke._pseudo_element(one(B), U),
           Hecke._pseudo_element(basis(B)[2], I)]))
    O = AlgebraOrders.order(lattice(B, R,
          [Hecke._pseudo_element(one(B), U),
           Hecke._pseudo_element(basis(B)[2], p*I)]))
    test_commutative_central_conductor(O, S, p)
  end

  K, _ = quadratic_field(-5)
  A = matrix_algebra(K, 2)
  R = maximal_order(K)
  T = maximal_order(Hecke.GenOrd(ZZ, K))
  @test_throws ArgumentError Hecke.central_conductor(
    AlgebraOrders.order(A, R, basis(A)),
    AlgebraOrders.order(A, T, basis(A)))
end

# Group and quaternion orders retain their ambient center embeddings.
@testset "Central conductors in other algebra types" begin
  for (A, d) in ((group_algebra(QQ, small_group(6, 1)), 3),
                  (quaternion_algebra(QQ, -1, -1), 1))
    S = AlgebraOrders.order(A, ZZ, basis(A))
    Z, iota = @inferred center(S)
    @test dim(algebra(Z)) == d
    @test domain(iota) === Z && codomain(iota) === S
    @test iota(one(Z)) == one(S)
    @test center(S)[1] === Z && center(S)[2] === iota
    O = AlgebraOrders.order(lattice(A, ZZ, [one(A)]) +
                            2*AlgebraOrders.underlying_lattice(S))
    F = @inferred Hecke.central_conductor(O, S)
    @test F == twosided_ideal(Z, 2*AlgebraOrders.underlying_lattice(Z))
    @test base_ring(F) === Z
    @test rank(F) == d
    @test Hecke.defines_order(AlgebraOrders.underlying_lattice(Z))
  end
end

# Conductors preserve the small order and distinguish left and right actions.
@testset "Conductors over PIDs" begin
  for (R, K, p) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    E = lattice(A, R, basis(A))
    S = AlgebraOrders.order(E)
    O = AlgebraOrders.order(lattice(A, R, [e11, e12, p*e21, e22]))
    left = E*A(K[p 0; 0 1])
    right = A(K[1 0; 0 p])*E
    @test left != right
    for (side, expected) in ((:left, left), (:right, right))
      I = conductor(O, S; side)
      C = Hecke.coefficient_lattice(I)
      @test base_ring(I) === O
      @test C == expected
      @test conductor(O, S, side) == I
      @test is_left_ideal(I) && is_right_ideal(I)
      @test issubset(C, AlgebraOrders.underlying_lattice(O))
      @test issubset(side === :left ? E*C : C*E, C)
      for a in basis(A), c in (K(0), K(1), p, inv(p))
        x = c*a
        products = side === :left ? (b*x for b in basis(E)) :
                                   (x*b for b in basis(E))
        @test (x in I) == all(y -> y in O, products)
      end
      if R === ZZ
        f, g = Hecke.to_old_world(O), Hecke.to_old_world(S)
        J = conductor(codomain(f), codomain(g), side)
        @test Hecke.coefficient_lattice(f \ J) == C
      end
    end
    @test conductor(O, S) == conductor(O, S; side = :left)
    F = @inferred conductor(O, S; side = :twosided)
    @test base_ring(F) === S
    @test Hecke.coefficient_lattice(F) == p*E
    @test Hecke.coefficient_lattice(conductor(O, O)) ==
          AlgebraOrders.underlying_lattice(O)
    @test_throws ArgumentError conductor(S, O)
    @test_throws ArgumentError conductor(O, S; side = :invalid)
    A2 = matrix_algebra(K, 2)
    @test_throws ArgumentError conductor(O,
      AlgebraOrders.order(lattice(A2, R, basis(A2))))
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    @test iszero(conductor(Z, Z)) && isone(conductor(Z, Z))
  end
end

@testset "Conductors over Dedekind domains" begin
  for (R, K, I, p) in algebra_order_dedekind_test_rings()
    U = fractional_ideal(ideal(R, one(R)))
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    E = lattice(A, R, [Hecke._pseudo_element(e, U) for e in basis(A)])
    S = AlgebraOrders.order(E)
    C = lattice(A, R, [Hecke._pseudo_element(e11, U),
                       Hecke._pseudo_element(e12, U),
                       Hecke._pseudo_element(e21, I),
                       Hecke._pseudo_element(e22, U)])
    O = AlgebraOrders.order(C)
    left = lattice(A, R, [Hecke._pseudo_element(e11, I),
                          Hecke._pseudo_element(e12, U),
                          Hecke._pseudo_element(e21, I),
                          Hecke._pseudo_element(e22, U)])
    right = lattice(A, R, [Hecke._pseudo_element(e11, U),
                           Hecke._pseudo_element(e12, U),
                           Hecke._pseudo_element(e21, I),
                           Hecke._pseudo_element(e22, I)])
    @test left != right
    for (side, expected) in ((:left, left), (:right, right))
      J = conductor(O, S; side)
      D = Hecke.coefficient_lattice(J)
      @test base_ring(J) === O
      @test D == expected
      @test conductor(O, S, side) == J
      @test is_left_ideal(J) && is_right_ideal(J)
      @test issubset(D, C)
      @test (side === :left ? E*D : D*E) == D
      for b in basis(A), c in (zero(K), one(K), p, inv(p))
        x = c*b
        products = side === :left ? (a*x for a in basis(A)) :
                                   (x*a for a in basis(A))
        @test (x in J) == all(y -> y in O, products)
      end
    end
    @test_throws ArgumentError conductor(S, O)
    @test Hecke.coefficient_lattice(conductor(O, O)) == C
    F = @inferred conductor(O, S; side = :twosided)
    @test base_ring(F) === S
    @test Hecke.underlying_module(F) == I*Hecke.underlying_module(S)
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    @test iszero(conductor(Z, Z)) && isone(conductor(Z, Z))
  end
end

# The radical of the Hurwitz order at 2 gives a conductor larger than 2M.
@testset "Two-sided conductor at a ramified prime" begin
  A = quaternion_algebra(QQ, -1, -1)
  M = maximal_order(AlgebraOrders.order(A, ZZ, basis(A)))
  P = Hecke.coefficient_lattice(pradical(M, 2))
  O = AlgebraOrders.order(lattice(A, ZZ, [one(A)]) + P)
  @test O != M
  F = @inferred conductor(O, M; side = :twosided)
  @test base_ring(F) === M
  @test Hecke.coefficient_lattice(F) == P
  Z, iota = center(M)
  g = Hecke.central_conductor(O, M)
  @test base_ring(g) === Z
  @test preimage(iota, F) == g
  L = image(iota, Hecke.coefficient_lattice(g))*M
  @test L == 2*AlgebraOrders.underlying_lattice(M)
  @test issubset(L, P) && L != P
end
