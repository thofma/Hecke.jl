# Local maximal orders use radical and prime idealizers over all coefficient rings.
@testset "Local maximal orders" begin
  function test_local_maximal_orders(R, K, p, C = nothing)
    A = matrix_algebra(K, 2)
    e11, e12 = A(K[1 0; 0 0]), A(K[0 1; 0 0])
    e21, e22 = A(K[0 0; 1 0]), A(K[0 0; 0 1])
    es = [e11, e12, e21, e22]
    U = C === nothing ? nothing : fractional_ideal(ideal(R, one(R)))
    orders = [AlgebraOrders.order(C === nothing ?
                lattice(A, R, [e11, e12, K(p)^m*e21, e22]) :
                lattice(A, R, pseudo_matrix(R, Hecke.coordinates(A, es),
                                           [U, inv(C), p^m*C, U])))
              for m in 0:3]
    for (m, O) in zip(0:3, orders)
      J = pradical(O, p)
      expected = if iszero(m)
        kernel(quo(O, p)[2])
      elseif C === nothing
        twosided_ideal(O, lattice(A, R,
          [K(p)*e11, e12, K(p)^m*e21, K(p)*e22]))
      else
        twosided_ideal(O, lattice(A, R,
          pseudo_matrix(R, Hecke.coordinates(A, es),
                        [p*U, inv(C), p^m*C, p*U])))
      end
      @test J == expected
      @test base_ring(J) === O && Hecke.is_full_lattice(J)
      @test is_left_ideal(J) && is_right_ideal(J)
      primes = prime_ideals_over(O, p)
      @test primes isa Vector{ideal_type(O)}
      @test length(primes) == (iszero(m) ? 1 : 2)
      @test reduce(intersect, primes) == J
      for P in primes
        @test base_ring(P) === O && !isone(P)
        @test is_left_ideal(P) && is_right_ideal(P)
        B, = quo(O, P, p)
        @test dim(B) == (iszero(m) ? 4 : 1)
      end
      H, Hrad = phereditary_overorder(O, p;
                                      return_pradical = Val(true))
      @test H isa typeof(O)
      @test base_ring(H) === R && algebra(H) === A
      @test base_ring(Hrad) === H
      @test Hrad == pradical(H, p)
      @test left_order(Hrad) == H
      @test issubset(O, H) &&
            AlgebraOrders.defines_order(AlgebraOrders.underlying_lattice(H))
      ih = C === nothing ? ideal(R, p^(2*div(m, 2))) : p^(2*div(m, 2))
      @test Hecke.module_index(O, H) == ih
      @test phereditary_overorder(H, p) === H
      if m <= 1
        @test H === O
      else
        @test H != O
      end

      M = pmaximal_overorder(O, p)
      @test M isa typeof(O)
      @test base_ring(M) === R && algebra(M) === A
      @test issubset(O, M) && issubset(H, M)
      @test AlgebraOrders.defines_order(AlgebraOrders.underlying_lattice(M))
      im = C === nothing ? ideal(R, p^m) : p^m
      @test Hecke.module_index(O, M) == im
      @test pmaximal_overorder(M, p) === M
      @test is_maximal(M, p)
      @test is_maximal(O, p) == iszero(m)
      @test length(prime_ideals_over(M, p)) == 1
      @test pradical(M, p) == kernel(quo(M, p)[2])
      iszero(m) && (@test M === O)
    end
    S = first(orders)
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    @test iszero(pradical(Z, p))
    @test isempty(prime_ideals_over(Z, p))
    @test phereditary_overorder(Z, p) === Z
    @test pmaximal_overorder(Z, p) === Z
    @test is_maximal(Z, p)
    badps = C === nothing ? (zero(R), one(R), p^2) :
            (ideal(R, zero(R)), ideal(R, one(R)), p^2)
    for bad in badps
      @test_throws ArgumentError phereditary_overorder(S, bad)
      @test_throws ArgumentError pmaximal_overorder(S, bad)
      @test_throws ArgumentError is_maximal(S, bad)
    end
  end

  for (R, K, p) in algebra_order_test_rings()
    test_local_maximal_orders(R, K, R(p))
  end
  for k in (GF(2), QQ)
    Kfun, t = rational_function_field(k, :t; cached = false)
    R = parent(numerator(t))
    p = k === QQ ? numerator(t) : numerator(t^2 + t + 1)
    test_local_maximal_orders(R, Kfun, p)
    Rinf = localization(Kfun, degree)
    test_local_maximal_orders(Rinf, Kfun, Rinf(inv(t)))
  end
  Knf, a = quadratic_field(-5)
  Rnf = maximal_order(Knf)
  Cnf = fractional_ideal(ideal(Rnf, 2, Rnf(1 + a)))
  @test !is_principal(numerator(Cnf))
  for ell in (2, 11)
    test_local_maximal_orders(Rnf, Knf,
      first(prime_decomposition(Rnf, ell))[1], Cnf)
  end
  Rgen = maximal_order(Hecke.GenOrd(ZZ, Knf))
  Pgen = first(prime_decomposition(Rgen, ZZ(2)))[1]
  test_local_maximal_orders(Rgen, Knf, Pgen, fractional_ideal(Pgen))
  kt, t = rational_function_field(GF(5), :t; cached = false)
  Kff, b = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                           cached = false)
  for Rff in (finite_maximal_order(Kff), infinite_maximal_order(Kff))
    p = base_ring(Rff) isa PolyRing ? t : inv(t)
    Pff = first(prime_decomposition(Rff, base_ring(Rff)(p)))[1]
    test_local_maximal_orders(Rff, Kff, Pff, fractional_ideal(Pff))
  end
end

# Enlargement is confined to the specified prime, and handles division factors.
@testset "Local maximality certificates" begin
  A = matrix_algebra(QQ, 2)
  e11, e12 = A(QQ[1 0; 0 0]), A(QQ[0 1; 0 0])
  e21, e22 = A(QQ[0 0; 1 0]), A(QQ[0 0; 0 1])
  O = AlgebraOrders.order(A, ZZ, [e11, e12, 6*e21, e22])
  M = @inferred pmaximal_overorder(O, 2)
  @test Hecke.module_index(O, M) == ideal(ZZ, 2)
  @test (@inferred is_maximal(M, 2))
  @test !is_maximal(M, 3)
  N = pmaximal_overorder(M, 3)
  @test Hecke.module_index(M, N) == ideal(ZZ, 3)
  @test Hecke.module_index(O, N) == ideal(ZZ, 6)
  @test is_maximal(N, 2) && is_maximal(N, 3)

  H = Hecke.quaternion_algebra2(-1, -1)
  L = AlgebraOrders.order(H, ZZ, basis(H))
  Q = AlgebraOrders.order(H, ZZ, [one(H), H[2], H[3],
        QQ(1//2)*(one(H) + H[2] + H[3] + H[4])])
  J = pradical(Q, 2)
  @test J^2 == 2*Q
  @test J != 2*Q
  @test prime_ideals_over(Q, 2) == [J]
  @test pmaximal_overorder(Q, 2) === Q
  @test is_maximal(Q, 2) && is_maximal(Q, 3)
  Mq = pmaximal_overorder(L, 2)
  @test Hecke.module_index(L, Mq) == ideal(ZZ, 2)
  @test discriminant(Mq) == discriminant(Q)
  old = Hecke.to_old_world(L)
  @test discriminant(Mq) == discriminant(pmaximal_overorder(codomain(old), 2))

  Rx, x = polynomial_ring(QQ, :x)
  B = associative_algebra(x^2 - 1)
  S = AlgebraOrders.order(B, ZZ, basis(B))
  T = pmaximal_overorder(S, 2)
  @test Hecke.module_index(S, T) == ideal(ZZ, 2)
  @test length(prime_ideals_over(T, 2)) == 2
  @test pmaximal_overorder(S, 3) === S
  @test discriminant(T) == discriminant(pmaximal_overorder(
    codomain(Hecke.to_old_world(S)), 2))

  Bnil = associative_algebra(x^2)
  Onil = AlgebraOrders.order(Bnil, ZZ, basis(Bnil))
  @test_throws ArgumentError phereditary_overorder(Onil, 2)
  @test_throws ArgumentError pmaximal_overorder(Onil, 2)
  @test_throws ArgumentError is_maximal(Onil, 2)
  Kins, t = rational_function_field(GF(2), :t; cached = false)
  Ry, y = polynomial_ring(Kins, :y)
  Bins = associative_algebra(y^2 - t)
  Oins = AlgebraOrders.order(Bins, parent(numerator(t)), basis(Bins))
  @test_throws ArgumentError pmaximal_overorder(Oins, numerator(t))
end


# Global certification checks every discriminant prime and caches complete results.
@testset "Global maximal orders" begin
  function test_global_maximal_orders(R, K, p, q, C = nothing)
    A = matrix_algebra(K, 2)
    es = [A(K[1 0; 0 0]), A(K[0 1; 0 0]),
          A(K[0 0; 1 0]), A(K[0 0; 0 1])]
    level = q === nothing ? p^2 : p^2*q
    U = C === nothing ? nothing : fractional_ideal(ideal(R, one(R)))
    L = C === nothing ? lattice(A, R, [es[1], es[2], K(level)*es[3], es[4]]) :
        lattice(A, R, pseudo_matrix(R, Hecke.coordinates(A, es),
                                   [U, C, level*inv(C), U]))
    O = AlgebraOrders.order(L)
    expected_index = C === nothing ? ideal(R, level) : level
    expected_disc = C === nothing ? -level^2 : level^2
    unit_disc = C === nothing ? -one(R) : ideal(R, one(R))
    @test !Hecke.is_known(is_maximal, O)
    @test !Hecke.is_maximal_known(O)
    @test discriminant(O) == expected_disc
    @test !is_maximal(O, p)
    @test !Hecke.is_known(is_maximal, O)
    @test !is_maximal(O)
    @test Hecke.is_known(is_maximal, O)
    @test !is_maximal(O)
    M = @inferred maximal_order(O)
    @test M isa typeof(O)
    @test base_ring(M) === R && algebra(M) === A
    @test issubset(O, M)
    @test AlgebraOrders.defines_order(AlgebraOrders.underlying_lattice(M))
    @test Hecke.module_index(O, M) == expected_index
    @test discriminant(M) == unit_disc
    @test Hecke.is_known(is_maximal, M) && is_maximal(M)
    @test !is_maximal(O)
    @test maximal_order(O) === M
    @test maximal_order(M) === M
    fresh = maximal_order(O; cached = false)
    @test issubset(O, fresh) && is_maximal(fresh)
    @test discriminant(fresh) == discriminant(M)
    @test maximal_order(O) === M

    S = AlgebraOrders.order(C === nothing ? lattice(A, R, es) :
        lattice(A, R, pseudo_matrix(R, Hecke.coordinates(A, es),
                                   [U, C, inv(C), U])))
    @test !Hecke.is_maximal_known(S)
    @test is_maximal(S)
    @test maximal_order(S) === S
    @test maximal_order(S; cached = false) === S
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    @test is_maximal(Z)
    @test maximal_order(Z) === Z
    @test isone(discriminant(Z))
  end

  test_global_maximal_orders(ZZ, QQ, ZZ(2), ZZ(3))
  for k in (GF(2), GF(5), QQ)
    Kfun, t = rational_function_field(k, :t; cached = false)
    Rpoly = parent(numerator(t))
    test_global_maximal_orders(Rpoly, Kfun, numerator(t), numerator(t + 1))
    Rinf = localization(Kfun, degree)
    test_global_maximal_orders(Rinf, Kfun, Rinf(inv(t)), nothing)
  end
  Knf, a = quadratic_field(-5)
  Rnf = maximal_order(Knf)
  Cnf = fractional_ideal(ideal(Rnf, 2, Rnf(1 + a)))
  @test !is_principal(numerator(Cnf))
  Pnf = first(prime_decomposition(Rnf, 2))[1]
  Qnf = first(prime_decomposition(Rnf, 3))[1]
  test_global_maximal_orders(Rnf, Knf, Pnf, Qnf, Cnf)
  Rgen = maximal_order(Hecke.GenOrd(ZZ, Knf))
  Pgen = first(prime_decomposition(Rgen, ZZ(2)))[1]
  Qgen = first(prime_decomposition(Rgen, ZZ(3)))[1]
  test_global_maximal_orders(Rgen, Knf, Pgen, Qgen, fractional_ideal(Pgen))
  for k in (GF(2), GF(5))
    kt, t = rational_function_field(k, :t; cached = false)
    f = characteristic(k) == 2 ? polynomial(kt, [t^3 + t + 1, 1, 1]) :
                                 polynomial(kt, [-t^3 - t - 1, 0, 1])
    Kff, b = function_field(f; cached = false)
    Rff = finite_maximal_order(Kff)
    Pff = first(prime_decomposition(Rff, base_ring(Rff)(t)))[1]
    Qff = first(prime_decomposition(Rff, base_ring(Rff)(t + 1)))[1]
    test_global_maximal_orders(Rff, Kff, Pff, Qff, fractional_ideal(Pff))
    Rff = infinite_maximal_order(Kff)
    Pff = first(prime_decomposition(Rff, base_ring(Rff)(inv(t))))[1]
    test_global_maximal_orders(Rff, Kff, Pff, nothing, fractional_ideal(Pff))
  end
end

# Squarefree and ramified discriminants certify maximal orders with nonunit disc.
@testset "Global maximality edge cases" begin
  Rx, x = polynomial_ring(QQ, :x)
  A = associative_algebra(x^2 - 5)
  a = basis(A)[2]
  S = AlgebraOrders.order(A, ZZ, [one(A), QQ(1//2)*(one(A) + a)])
  @test discriminant(S) == 5
  @test is_maximal(S)
  @test maximal_order(S) === S
  O = AlgebraOrders.order(A, ZZ, basis(A))
  M = maximal_order(O)
  @test discriminant(M) == 5 && Hecke.module_index(O, M) == ideal(ZZ, 2)
  @test discriminant(M) == discriminant(maximal_order(codomain(Hecke.to_old_world(O))))

  H = quaternion_algebra(QQ, -1, -1)
  L = AlgebraOrders.order(H, ZZ, basis(H))
  Q = AlgebraOrders.order(H, ZZ, [one(H), H[2], H[3],
        QQ(1//2)*(one(H) + H[2] + H[3] + H[4])])
  @test abs(discriminant(Q)) == 4
  @test is_maximal(Q) && maximal_order(Q) === Q
  @test abs(discriminant(maximal_order(L))) == 4
  @test !is_maximal(L)
  O = AlgebraOrders.order(H, ZZ, [one(H), 3*H[2], 3*H[3],
        QQ(3//2)*(one(H) + H[2] + H[3] + H[4])])
  @test is_maximal(O, 2)
  @test !is_maximal(O)
  M = maximal_order(O)
  @test abs(discriminant(M)) == 4
  @test Hecke.module_index(O, M) == ideal(ZZ, 27)

  G = group_algebra(QQ, FinGenAbGroup([2]); cached = false)
  e = QQ(1//2)*(one(G) + basis(G)[2])
  O = AlgebraOrders.order(G, ZZ, [one(G), 3*e])
  @test is_maximal(O, 2)
  @test !Hecke.is_maximal_known(O)
  @test discriminant(O) == 9 && !is_maximal(O)
  @test discriminant(maximal_order(O)) == 1

  B = associative_algebra(x^2)
  O = AlgebraOrders.order(B, ZZ, basis(B))
  @test_throws ArgumentError maximal_order(O)
  @test_throws ArgumentError is_maximal(O)
  Kins, t = rational_function_field(GF(2), :t; cached = false)
  Ry, y = polynomial_ring(Kins, :y)
  B = associative_algebra(y^2 - t)
  O = AlgebraOrders.order(B, parent(numerator(t)), basis(B))
  @test_throws ArgumentError maximal_order(O)
  @test_throws ArgumentError is_maximal(O)
end

# Maximality over an extension function field includes products of algebras.
@testset "Maximal orders over an extension function field" begin
  kt, t = rational_function_field(GF(2), :t; cached = false)
  K, a = function_field(polynomial(kt, [t^3 + t + 1, 1, 1]))
  _, y = polynomial_ring(K, :y)
  A = associative_algebra(y^2 - y)
  e = basis(A)[2]
  T, = StructureConstantAlgebra(matrix_algebra(K, 2))
  C, = Hecke.direct_product([T, associative_algebra(y - 1)])
  B = associative_algebra(y^2)
  D = associative_algebra(y^2 - K(t))
  for (R, p) in ((finite_maximal_order(K), t),
                 (infinite_maximal_order(K), inv(t)))
    S = AlgebraOrders.order(A, R, basis(A))
    @test is_maximal(S)
    @test isone(discriminant(S))
    O = AlgebraOrders.order(A, R, [one(A), K(p)*e])
    @test !is_maximal(O)
    @test maximal_order(O) == S

    S = AlgebraOrders.order(C, R, basis(C))
    @test is_maximal(S)
    @test isone(discriminant(S))
    for E in (B, D)
      O = AlgebraOrders.order(E, R, [one(E), K(p)*basis(E)[2]])
      @test_throws ArgumentError is_maximal(O)
      @test_throws ArgumentError maximal_order(O)
    end
  end
end
