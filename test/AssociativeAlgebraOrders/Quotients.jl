# Residue algebras preserve products, identities, kernels, and ideal pullbacks.
@testset "Residue algebras of orders" begin
  function test_residue_projection(O, I, p, expected_dimension)
    B, f = quo(O, I, p)
    if !(base_ring(O) isa Hecke.GenOrd)
      @test typeof(@inferred quo(O, I, p)) == typeof((B, f))
    end
    RtoF = Hecke.ring_map(f)
    F = base_ring(B)
    @test f isa AlgebraOrders.AssociativeAlgebraOrderMap
    @test domain(f) === O && codomain(f) === B
    @test dim(B) == expected_dimension
    @test domain(RtoF) === base_ring(O) && codomain(RtoF) === F
    @test image(f) === B
    @test (@inferred kernel(f)) == I
    @test iszero(image(f, I))
    @test base_ring(kernel(f)) === O
    @test is_left_ideal(kernel(f)) && is_right_ideal(kernel(f))
    @test (@inferred is_surjective(f))
    @test (@inferred is_injective(f)) == iszero(O)
    @test (@inferred is_bijective(f)) == iszero(O)
    @test f(one(O)) == one(B)
    @test iszero(f(zero(O)))
    @test iszero(preimage(f, zero(B)))
    @test occursin("Homomorphism from an associative algebra order",
                   sprint(show, MIME"text/plain"(), f))
    @test (@inferred show(IOBuffer(), MIME"text/plain"(), f)) === nothing
    @test (@inferred show(IOBuffer(), f)) === nothing
    b = [@inferred(preimage(f, y)) for y in basis(B)]
    for x in b
      @test parent(x) === O
      @test (@inferred image(f, x)) == f(x)
      @test f(preimage(f, f(x))) == f(x)
      @test f(f \ f(x)) == f(x)
      @test x - preimage(f, f(x)) in I
      for c in (base_ring(O)(-1), base_ring(O)(2))
        @test f(c*x) == RtoF(c)*f(x)
      end
      for y in b
        @test f(x + y) == f(x) + f(y)
        @test f(x*y) == f(x)*f(y)
      end
    end
    for y in basis(B)
      @test (@inferred f(preimage(f, y))) == y
      @test f(preimage(f, F(2)*y)) == F(2)*y
    end
    Z = ideal(B, elem_type(B)[]; side = :twosided)
    U = ideal(B, [one(B)]; side = :twosided)
    @test (@inferred preimage(f, Z)) == I
    @test (@inferred preimage(f, U)) == twosided_ideal(O, one(O))
    other_O = AlgebraOrders.order(AlgebraOrders.underlying_lattice(O))
    @test_throws ArgumentError f(other_O(one(algebra(O))))
    other_B, = quo(O, I, p)
    @test_throws ArgumentError preimage(f, zero(other_B))
    @test_throws ArgumentError preimage(f,
      ideal(other_B, elem_type(other_B)[]; side = :twosided))
    return B, f
  end

  function test_residue_order(R, K, p, C = nothing)
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    if C === nothing
      L = lattice(A, R, [e11, e12, K(p)*e21, e22])
      N = lattice(A, R, [K(p)*e11, e12, K(p)*e21, K(p)*e22])
    else
      U = fractional_ideal(ideal(R, one(R)))
      L = lattice(A, R, pseudo_matrix(R, identity_matrix(K, 4),
                                     [U, inv(C), p*C, U]))
      N = lattice(A, R, pseudo_matrix(R, identity_matrix(K, 4),
                                     [p*U, inv(C), p*C, p*U]))
    end
    O = AlgebraOrders.order(L)
    I = twosided_ideal(O, N)
    B, f = quo(O, p)
    P = kernel(f)
    test_residue_projection(O, P, p, 4)
    D, g = test_residue_projection(O, I, p, 2)
    @test !is_commutative(B)
    @test is_commutative(D)
    @test dim(radical(B)) == 2
    @test iszero(radical(D))
    @test preimage(f, radical(B)) == I
    @test image(f, I) == radical(B)
    @test g(O(e11))*g(O(e22)) == zero(D)
    @test g(O(e11)) + g(O(e22)) == one(D)
    @test !iszero(g(O(e11))) && !iszero(g(O(e22)))
    J = ideal(B, [f(O(e11))]; side = :left)
    @test image(f, left_ideal(O, O(e11))) == J
    @test image(g, left_ideal(O, O(e11))) == left_ideal(D, g(O(e11)))
    @test !is_right_ideal(J)
    @test_throws ArgumentError preimage(f, J)

    C0, = Hecke.StructureConstantAlgebra(O, I, p)
    @test dim(C0) == 2 && is_commutative(C0)
    @test_throws ArgumentError quo(O, zero(I), p)
    @test_throws ArgumentError quo(O, P^2, p)
    J = left_ideal(O, O(e11)) + P
    @test !is_right_ideal(J)
    @test_throws ArgumentError quo(O, J, p)
    O2 = AlgebraOrders.order(L)
    @test_throws ArgumentError quo(O, twosided_ideal(O2, one(O2)), p)
    badps = C === nothing ? (zero(R), one(R), p^2) :
            (ideal(R, zero(R)), ideal(R, one(R)), p^2)
    for badp in badps
      @test_throws ArgumentError quo(O, badp)
      @test_throws ArgumentError quo(O, I, badp)
    end
    test_residue_projection(O, twosided_ideal(O, one(O)), p, 0)
    ZO = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    ZB, z = quo(ZO, p)
    @test dim(ZB) == 0 && z(one(ZO)) == one(ZB)
    @test is_bijective(z) && iszero(kernel(z))
    test_residue_projection(ZO, twosided_ideal(ZO, zero(ZO)), p, 0)

    if R === ZZ || R isa Hecke.AbsNumFieldOrder
      old = Hecke.to_old_world(O)
      for (H, E) in ((P, B), (I, D))
        Eold, = quo(codomain(old), old(H), p)
        @test dim(Eold) == dim(E)
        @test is_commutative(Eold) == is_commutative(E)
        @test dim(radical(Eold)) == dim(radical(E))
      end
    end
  end

  test_residue_order(ZZ, QQ, ZZ(2))
  A = matrix_algebra(QQ, 1)
  @test dim(first(quo(AlgebraOrders.order(A, ZZ, [one(A)]), 2))) == 1
  for k in (GF(2), QQ)
    K, t = rational_function_field(k, :t; cached = false)
    R = parent(numerator(t))
    p = k === QQ ? numerator(t) : numerator(t^2 + t + 1)
    test_residue_order(R, K, p)
    test_residue_order(localization(K, degree), K,
                       localization(K, degree)(inv(t)))
  end
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  C = fractional_ideal(ideal(R, 2, R(1 + a)))
  @test !is_principal(numerator(C))
  for ell in (2, 11)
    test_residue_order(R, K, first(prime_decomposition(R, ell))[1], C)
  end
  S = maximal_order(Hecke.GenOrd(ZZ, K))
  P = first(prime_decomposition(S, ZZ(2)))[1]
  test_residue_order(S, K, P, fractional_ideal(P))
  kt, t = rational_function_field(GF(5), :t; cached = false)
  Kff, b = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                           cached = false)
  for R in (finite_maximal_order(Kff), infinite_maximal_order(Kff))
    p = base_ring(R) isa PolyRing ? t : inv(t)
    P = first(prime_decomposition(R, base_ring(R)(p)))[1]
    test_residue_order(R, Kff, P, fractional_ideal(P))
  end
end

# Check that the quotient units generate the expected groups.
@testset "Unit and K1 generators of finite order quotients" begin
  function generated_group(Q, gs)
    elements = [one(Q)]
    seen = Set(elements)
    for x in elements, g in gs
      y = x*g
      if !(y in seen)
        push!(elements, y)
        push!(seen, y)
      end
    end
    return seen
  end

  function check_generators(Q, gs)
    @test eltype(gs) == elem_type(Q)
    @test all(g -> parent(g) === Q && is_unit(g), gs)
  end

  A = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  for (m, n_units, n_k1) in ((2, 6, 1), (3, 48, 2), (4, 96, 2), (6, 288, 2))
    Q, f = quo(O, twosided_ideal(O, m))
    units, k1 = unit_group_generators(Q), K1_generators(Q)
    check_generators(Q, units)
    check_generators(Q, k1)
    @test length(generated_group(Q, units)) == n_units
    # The determinant induces the K1 isomorphism for the matrix ring.
    determinants = [Q(normred(preimage(f, g))) for g in k1]
    @test length(generated_group(Q, determinants)) == n_k1
  end

  Q, f = quo(O, twosided_ideal(O, 16))
  k1 = K1_generators(Q)
  check_generators(Q, k1)
  determinants = [Q(normred(preimage(f, g))) for g in k1]
  @test length(generated_group(Q, determinants)) == 8

  Q, _ = quo(O, twosided_ideal(O, 1))
  @test unit_group_generators(Q) == K1_generators(Q) == elem_type(Q)[]
  Q, _ = quo(O, twosided_ideal(O, 0))
  @test_throws ArgumentError unit_group_generators(Q)
  @test_throws ArgumentError K1_generators(Q)

  function test_commutative_quotient(O, modulus, n_units)
    Q, _ = quo(O, twosided_ideal(O, modulus))
    units, k1 = unit_group_generators(Q), K1_generators(Q)
    check_generators(Q, units)
    check_generators(Q, k1)
    G = generated_group(Q, units)
    @test length(G) == n_units
    @test G == generated_group(Q, k1)
  end

  _, x = polynomial_ring(QQ, :x)
  B = associative_algebra(x^2 - x)
  e = basis(B)[2]
  O = AlgebraOrders.order(B, ZZ, [one(B), 2*e])
  # At 3 the nonmaximal center splits, with factors of orders 9 and 3.
  test_commutative_quotient(O, 9*e + 3*(one(B) - e), 12)
  # At 2 the same center has one prime, and the residue algebra has radical.
  test_commutative_quotient(O, 2, 2)

  B = associative_algebra(x^2)
  O = AlgebraOrders.order(B, ZZ, basis(B))
  test_commutative_quotient(O, 3, 6)

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = ideal(R, 2, R(1 + a))
  _, y = polynomial_ring(K, :y)
  B = associative_algebra(y^2 - y)
  O = AlgebraOrders.order(B, R, basis(B))
  test_commutative_quotient(O, basis(P^3), 16)

  K, t = rational_function_field(GF(3), :t)
  R = parent(numerator(t))
  B = matrix_algebra(K, 1)
  O = AlgebraOrders.order(B, R, basis(B))
  test_commutative_quotient(O, R((t^2 + 1)^2), 72)
end

# Finite models preserve the additive group, multiplication, and parents.
@testset "Finite ring models of order quotients" begin
  function test_model(O, I, n)
    Q, _ = quo(O, I)
    R, f = finite_ring(Q)
    @test domain(f) === R && codomain(f) === Q
    @test order(R) == n
    @test f(zero(R)) == zero(Q)
    @test f(one(R)) == one(Q)
    gs = [zero(R); one(R); additive_generators(R)]
    @test all(x -> preimage(f, f(x)) == x, gs)
    @test all(f(x + y) == f(x) + f(y) for x in gs for y in gs)
    @test all(f(x*y) == f(x)*f(y) for x in gs for y in gs)
  end

  A = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  test_model(O, twosided_ideal(O, 6), 6^4)
  test_model(O, twosided_ideal(O, 1), 1)

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = ideal(R, 2, R(1 + a))
  A = matrix_algebra(K, 1)
  O = AlgebraOrders.order(A, R, basis(A))
  test_model(O, twosided_ideal(O, basis(P^3)), 8)

  for (R, K, p) in algebra_order_test_rings()[2:3]
    A = matrix_algebra(K, 1)
    O = AlgebraOrders.order(A, R, basis(A))
    test_model(O, twosided_ideal(O, R(p)^2), 7^2)
  end
  for (R, K, _, p) in algebra_order_dedekind_test_rings()[3:4]
    A = matrix_algebra(K, 1)
    O = AlgebraOrders.order(A, R, basis(A))
    test_model(O, twosided_ideal(O, R(p)^2), 5^4)
  end
end

# General quotient rings and quotient orders represent the exact kernel.
@testset "General quotients of orders" begin
  function test_general_quotient(O, I, x, y)
    Q, f = quo(O, I)
    @test domain(f) === O && codomain(f) === Q
    @test base_ring(Q) === base_ring(O)
    @test ideal(Q) === I
    @test kernel(f) == I
    @test is_surjective(f) && is_injective(f) == iszero(I)
    @test f(x + y) == f(x) + f(y)
    @test f(x - y) == f(x) - f(y)
    @test f(x*y) == f(x)*f(y)
    @test f(base_ring(O)(2)*x) == base_ring(O)(2)*f(x)
    @test f(zero(O)) == zero(Q) && iszero(zero(Q))
    @test f(one(O)) == one(Q) && isone(one(Q))
    @test f(preimage(f, f(x))) == f(x)
    @test x - preimage(f, f(x)) in I
    @test hash(f(x)) == hash(f(preimage(f, f(x))))
    @test deepcopy(f(x)) == f(x)
    @test inv(f(one(O))) == one(Q)
    T, = quo(O, I)
    @test_throws ArgumentError preimage(f, zero(T))
  end

  for (R, K, p) in algebra_order_test_rings()
    A = matrix_algebra(K, 2)
    O = AlgebraOrders.order(A, R, basis(A))
    x, y = O(basis(A)[2]) + one(O), O(basis(A)[3]) + one(O)
    m = R(p)^2
    I = twosided_ideal(O, m)
    test_general_quotient(O, I, x, y)
    Q, f = quo(O, I)
    @test inv(f(x)) == f(one(O) - O(basis(A)[2]))
    @test is_unit(f(x)) && !is_unit(zero(Q))
    @test f(x)^(-2) == inv(f(x))*inv(f(x))
    large = ZZ(2)^80 + 1
    for n in (ZZ(0), ZZ(2), ZZ(-2), large, -large, typemin(Int))
      @test f(x)^n == f(one(O) + O(K(n)*basis(A)[2]))
    end
    @test_throws ArgumentError inv(zero(Q))
    J = left_ideal(O, O(basis(A)[1]))
    @test_throws ArgumentError quo(O, J)
    @test_throws ArgumentError Hecke.quotient_order(O, J)
    @test_throws ArgumentError Hecke.quotient_order(O, twosided_ideal(O, m))
    if R === ZZ
      @test f(O(3))^ZZ(-1) == f(O(3))
      test_general_quotient(O, twosided_ideal(O, 12), x, y)
      test_general_quotient(O, zero(I), x, y)
      test_general_quotient(O, one(I), x, y)
    end
  end

  function test_quotient_order(R, K, C, a)
    Rx, x = polynomial_ring(K, :x)
    A = associative_algebra(x^2 - x)
    O = AlgebraOrders.order(A, R, basis(A))
    e = O(basis(A)[2])
    I = twosided_ideal(O, e)
    test_general_quotient(O, I, one(O) + e, e)
    test_general_quotient(O, R(a)*I, one(O) + e, e)
    Q, f = Hecke.quotient_order(O, I)
    @test is_surjective(f) && !is_injective(f) && kernel(f) == I
    @test degree(Q) == 1 && base_ring(Q) === R
    @test f(one(O)) == one(Q) && iszero(f(e))
    @test preimage(f, one(Q)) - one(O) in I
    @test image(f) == AlgebraOrders.underlying_lattice(Q)
    @test iszero(first(Hecke.quotient_order(O, twosided_ideal(O, one(O)))))
    @test is_bijective(last(Hecke.quotient_order(O, zero(I))))
    @test_throws ArgumentError Hecke.quotient_order(O, R(a)*I)

    if C !== nothing
      U = fractional_ideal(ideal(R, one(R)))
      L = lattice(A, R, pseudo_matrix(R, identity_matrix(K, 2), [U, C]))
      P = AlgebraOrders.order(L)
      J = twosided_ideal(P, lattice(A, R, pseudo_matrix(R,
               matrix(K, 1, 2, [zero(K), one(K)]), [C])))
      S, g = Hecke.quotient_order(P, J)
      @test kernel(g) == J && is_surjective(g) && degree(S) == 1
      test_general_quotient(P, R(a)^2*twosided_ideal(P, one(P)), one(P), P(a*basis(A)[2]))

      F = associative_algebra(x)
      B, maps = direct_product(A, F)
      L = lattice(B, R, pseudo_matrix(R, identity_matrix(K, 3), [U, C, U]))
      T = AlgebraOrders.order(L)
      H = twosided_ideal(T, maps[2](one(F)))
      S, g = Hecke.quotient_order(T, H)
      @test kernel(g) == H && is_surjective(g) && degree(S) == 2
      W = AlgebraOrders.order(algebra(S), R, basis(algebra(S)))
      @test Hecke.module_index(S, W) == numerator(C)
    end
  end
  for (R, K, a) in algebra_order_test_rings()
    test_quotient_order(R, K, nothing, a)
  end
  for (R, K, C, a) in algebra_order_dedekind_test_rings()
    test_quotient_order(R, K, C, a)
  end
end
