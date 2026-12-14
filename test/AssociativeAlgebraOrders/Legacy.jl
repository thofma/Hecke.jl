# The legacy bridge preserves parents, lattice data, and certified sidedness.
@testset "Legacy order bridge over PIDs" begin
  for (R, K, p) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    @test Hecke.order_type(A, R) === Hecke.AlgAssAbsOrd{typeof(A), typeof(R)}
    C = lattice(A, R, basis(A))
    O = AlgebraOrders.order(C)
    f = Hecke.to_old_world(O)
    OO = codomain(f)
    @test f === Hecke.to_old_world(O)
    @test domain(f) === O
    @test OO isa Hecke.AlgAssAbsOrd
    @test algebra(OO) === A && base_ring(OO) === R
    @test Hecke.AssociativeAlgebraOrder(OO) === O
    @test sprint(show, f) isa String

    x = O(A(K[1 1; 0 0]))
    y = O(A(K[0 0; 1 1]))
    for z in (zero(O), one(O), x, y)
      @test parent(f(z)) === OO
      @test parent(f \ f(z)) === O
      @test f \ f(z) == z
      @test f(f \ f(z)) == f(z)
      @test elem_in_algebra(f(z)) == elem_in_algebra(z)
    end
    @test f(x + y) == f(x) + f(y)
    @test f(x*y) == f(x)*f(y)
    @test f(O(R(p))*x) == f(O(R(p)))*f(x)
    fx = f(x)
    zero!(fx)
    @test !iszero(x)
    fy = f(y)
    z = f \ fy
    zero!(z)
    @test !iszero(fy)

    e = A(K[1 0; 0 0])
    for (side, N) in ((:scalar, lattice(A, R, [e])),
                      (:scalar, inv(p)*C),
                      (:scalar, Hecke.zero_lattice(A, R)),
                      (:left, C*e), (:right, e*C),
                      (:twosided, p*C), (:twosided, inv(p)*C),
                      (:left, Hecke.zero_lattice(A, R)))
      L = side === :scalar ? N : lattice(A, O, N; side)
      J = f(L)
      @test J isa Hecke.AlgAssAbsOrdIdl
      @test Hecke.order(J) === OO
      @test iszero(J) == iszero(L)
      M = f \ J
      @test M == L
      @test rank(M) == rank(L)
      @test M.side === side
      @test base_ring(M) === base_ring(L)
      @test Hecke.coefficient_lattice(M) == Hecke.coefficient_lattice(L)
      @test f(M) == J
      @test preimage(f, J; side = :scalar) == Hecke.coefficient_lattice(L)
    end
    @test f(left_ideal(O, O(e))) == f(lattice(A, O, C*e; side = :left))
    @test f(twosided_ideal(O, R(p))) == f(lattice(A, O, p*C; side = :twosided))

    L = lattice(A, O, p*C; side = :right)
    J = f(L)
    @test preimage(f, J; side = :right) == L
    if R === ZZ
      @test is_left_ideal(J)
      @test (f \ J).side === :twosided
      S = J + J
      @test Hecke.coefficient_lattice(f \ S) == p*C
      @test preimage(f, S; side = :twosided) ==
            lattice(A, O, p*C; side = :twosided)
      @test Hecke.coefficient_lattice(f \ (J*J)) == (p^2)*C
    end

    Bn = identity_matrix(K, 4)
    Bn[1, 2] = one(K)
    N = lattice(A, R, Bn; is_basis_matrix = true)
    @test Hecke.coefficient_lattice(f \ f(N)) == C

    B = basis_matrix(C)
    H = Hecke.ideal(A, R, B)
    @test base_ring(f \ H) === R
    H.isleft = H.isright = 1
    @test base_ring(f \ H) === R
    @test base_ring(preimage(f, H; side = :twosided)) === O
    T = f(lattice(A, R, [e]))
    @test_throws ArgumentError preimage(f, T; side = :left)
    @test_throws ArgumentError preimage(f, T; side = :invalid)

    O2 = AlgebraOrders.order(C)
    OO2 = Hecke.order(A, R, B; cached = false)
    @test_throws ArgumentError f(one(O2))
    @test_throws ArgumentError f \ one(OO2)
    @test_throws ArgumentError f(lattice(A, O2, C))
    @test_throws ArgumentError f(twosided_ideal(O2, one(R)))
    @test_throws ArgumentError f \ Hecke.ideal(A, OO2, B)
    A2 = matrix_algebra(K, 2)
    @test_throws ArgumentError f(lattice(A2, R, basis(A2)))
    @test_throws ArgumentError f \ Hecke.ideal(A2, R, B)
    V = Hecke.Amodule(A, matrix.(basis(A)))
    @test_throws ArgumentError f(lattice(V, R, identity_matrix(K, 2)))

    D = A(K[p 0; 0 1])
    OC = AlgebraOrders.order(D*C*inv(D))
    g = Hecke.to_old_world(OC)
    z = OC(D*elem_in_algebra(x)*inv(D))
    @test g \ g(z) == z
    @test parent(g \ g(z)) === OC

    OC2 = AlgebraOrders.order(C)
    g2 = Hecke.to_old_world(OC2)
    basis_matrix(codomain(g2); copy = false)[1, 1] = K(99)
    @test basis_matrix(OC2) == B
    J2 = f(C)
    basis_matrix(J2; copy = false)[1, 1] = K(99)
    @test basis_matrix(C) == B
    M2 = f \ f(C)
    basis_matrix(M2; copy = false)[1, 1] = K(99)
    @test basis_matrix(C) == B

    original = Hecke.order(A, R, B; cached = false)
    N = Hecke.AssociativeAlgebraOrder(original)
    @test Hecke.AssociativeAlgebraOrder(original) === N
    @test codomain(Hecke.to_old_world(N)) === original
    @test Hecke.to_old_world(N) \ one(original) == one(N)
  end
end

@testset "Legacy bridge over Dedekind domains" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = fractional_ideal(R, ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(P))
  U = fractional_ideal(R, one(R))
  A = matrix_algebra(K, 2)
  B = pseudo_matrix(R, identity_matrix(K, 4), [U, inv(P), P, U])
  C = lattice(A, R, B)
  O = AlgebraOrders.order(C)
  f = Hecke.to_old_world(O)
  OO = codomain(f)
  @test OO isa Hecke.AlgAssRelOrd
  @test f === Hecke.to_old_world(O)
  @test domain(f) === O
  @test algebra(OO) === A && base_ring(OO) === R
  @test base_ring(basis_pmatrix(OO)) === R
  @test lattice(A, R, basis_pmatrix(OO)) == C
  x = O(A(K[1 (1 + a); 0 0]))
  y = O(A(K[0 0; 2 1]))
  for z in (zero(O), one(O), x, y)
    @test parent(f(z)) === OO
    @test parent(f \ f(z)) === O
    @test f \ f(z) == z
    @test f(f \ f(z)) == f(z)
  end
  @test f(x + y) == f(x) + f(y)
  @test f(x*y) == f(x)*f(y)
  N = identity_matrix(K, 4)
  N[1, 2] = one(K)
  N = lattice(A, R, pseudo_matrix(R, N, [U, U, U, U]);
              is_basis_matrix = true)
  @test f \ f(N) == lattice(A, R, basis(A))

  e = A(K[1 0; 0 0])
  S = lattice(A, R, [Hecke._pseudo_element(e, P)])
  for (side, N) in ((:scalar, S), (:scalar, C),
                    (:left, C*e), (:right, e*C),
                    (:twosided, K(1//2)*C),
                    (:twosided, lattice(A, R, P*Hecke.underlying_module(C))),
                    (:scalar, Hecke.zero_lattice(A, R)),
                    (:right, Hecke.zero_lattice(A, R)))
    L = side === :scalar ? N : lattice(A, O, N; side)
    J = f(L)
    @test J isa Hecke.AlgAssRelOrdIdl
    @test nrows(basis_pmatrix(J)) == dim(A)
    @test Hecke.order(J) === OO
    @test iszero(J) == iszero(L)
    M = f \ J
    @test M == L
    @test rank(M) == rank(L)
    @test base_ring(M) === base_ring(L)
    @test M.side === side
    @test Hecke.coefficient_lattice(M) == Hecke.coefficient_lattice(L)
    @test f(M) == J
    @test preimage(f, J; side = :scalar) == Hecke.coefficient_lattice(L)
  end
  @test f(left_ideal(O, O(e))) == f(lattice(A, O, C*e; side = :left))
  J = f(lattice(A, O, 2*C; side = :right))
  @test is_left_ideal(J)
  @test (f \ J).side === :twosided
  @test Hecke.coefficient_lattice(f \ (J + J)) == 2*C
  @test Hecke.coefficient_lattice(f \ (J*J)) == 4*C
  @test preimage(f, J + J; side = :right) ==
        lattice(A, O, 2*C; side = :right)

  H = Hecke.ideal(A, basis_pmatrix(OO))
  H.isleft = H.isright = 1
  @test base_ring(f \ H) === R
  @test base_ring(preimage(f, H; side = :twosided)) === O
  @test_throws ArgumentError preimage(f, f(S); side = :right)
  O2 = AlgebraOrders.order(C)
  OO2 = Hecke.order(A, basis_pmatrix(O))
  @test_throws ArgumentError f(one(O2))
  @test_throws ArgumentError f \ one(OO2)
  @test_throws ArgumentError f(lattice(A, O2, C))
  @test_throws ArgumentError f \ Hecke.ideal(A, OO2, basis_pmatrix(O))
  @test_throws ArgumentError f \ Hecke.ideal(matrix_algebra(QQ, 2),
                                           identity_matrix(QQ, 4))
  R2 = maximal_order(Hecke.GenOrd(ZZ, K))
  B2 = pseudo_matrix(R2, identity_matrix(K, 4),
                     [fractional_ideal(ideal(R2, one(R2))) for _ in 1:4])
  @test_throws ArgumentError f(lattice(A, R2, B2))
  H2 = Hecke.ideal(A, B2)
  @test_throws ArgumentError f \ H2

  B0 = basis_pmatrix(C)
  J = f(C)
  matrix(basis_pmatrix(J; copy = false))[1, 1] = K(99)
  @test basis_pmatrix(C) == B0
  ideals = coefficient_ideals(basis_pmatrix(OO; copy = false))
  ideals[1] = K(2)*ideals[1]
  @test basis_pmatrix(O) == B0

  kt, t = rational_function_field(GF(5), :t; cached = false)
  F, = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  RF = finite_maximal_order(F)
  AF = matrix_algebra(F, 2)
  BF = pseudo_matrix(RF, identity_matrix(F, 4),
                     [fractional_ideal(ideal(RF, one(RF))) for _ in 1:4])
  OF = AlgebraOrders.order(lattice(AF, RF, BF))
  @test_throws ArgumentError Hecke.to_old_world(OF)
end

@testset "Zero-dimensional legacy bridges" begin
  K, = quadratic_field(-5)
  R = maximal_order(K)
  for (R, K) in ((ZZ, QQ), (R, K))
    A = zero_algebra(K)
    O = AlgebraOrders.order(Hecke.zero_lattice(A, R))
    f = Hecke.to_old_world(O)
    @test f \ f(zero(O)) == zero(O)
    for side in (:scalar, :left, :right, :twosided)
      L = side === :scalar ? Hecke.zero_lattice(A, R) :
                             Hecke.zero_lattice(A, O; side)
      @test iszero(f(L))
      @test f \ f(L) == L
    end
  end
end
