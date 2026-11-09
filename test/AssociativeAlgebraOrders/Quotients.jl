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
