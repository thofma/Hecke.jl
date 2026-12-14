# Local comparisons and gluing preserve specified and untouched localizations.
@testset "Local embedded modules" begin
  function test_local_comparisons(M, N, p)
    Z = 0*M
    @test is_subset_locally(N, M, p)
    @test !is_subset_locally(M, N, p)
    @test !is_equal_locally(M, N, p)
    @test is_equal_locally(M, M, p)
    @test is_equal_locally(Z, Z, p)
    @test is_subset_locally(Z, M, p)
    @test !is_subset_locally(M, Z, p)
    @test !is_equal_locally(M, Z, p)
    @test lattice_with_local_conditions(M, [], []) === M
    @test lattice_with_local_conditions(M, [p], [M]) == M
    @test_throws ArgumentError lattice_with_local_conditions(M, [p], [])
    @test_throws ArgumentError lattice_with_local_conditions(M, [p, p], [M, M])
    @test_throws ArgumentError lattice_with_local_conditions(M, [p], [Z])
  end

  F, t = rational_function_field(GF(7), "t")
  for (R, K, p, q) in ((ZZ, QQ, ZZ(2), ZZ(3)),
                        (parent(numerator(t)), F,
                         numerator(t), numerator(t + 1)))
    a, b = K(p), K(q)
    M = Hecke.embedded_module(R, K, K[inv(a) 1 0; 0 0 a])
    test_local_comparisons(M, p*M, p)
    @test is_equal_locally(M, q*M, p)
    N, T = (b^4/a^2)*M, (a^5*b^3)*M
    L = lattice_with_local_conditions(M, [p, q], [N, T])
    @test L == (b^3/a^2)*M
    @test is_equal_locally(L, N, p)
    @test is_equal_locally(L, T, q)
    @test lattice_with_local_conditions(M, [q, p], [T, N]) == L
    @test lattice_with_local_conditions(M, [p], [N]) == inv(a)^2*M
    @test_throws ArgumentError lattice_with_local_conditions(M, [p, -p], [M, M])
    @test_throws ArgumentError is_subset_locally(M, M, p*q)
    @test_throws ArgumentError is_equal_locally(M, M, zero(R))
    W = Hecke.embedded_module(R, K, K[0 1 0; 0 0 1])
    @test !is_subset_locally(M, W, p)
    @test !is_equal_locally(M, W, p)
    @test_throws ArgumentError lattice_with_local_conditions(M, [p], [W])
  end

  R = localization(F, degree)
  p = R(inv(t))
  M = Hecke.embedded_module(R, F, F[t 1 0; 0 0 inv(t)])
  test_local_comparisons(M, p*M, p)
  @test lattice_with_local_conditions(M, [p], [t^3*M]) == t^3*M

  function test_dedekind_local(R, K, P, Q = nothing)
    U = fractional_ideal(ideal(R, one(R)))
    a = fractional_ideal(P)
    M = Hecke.embedded_module(R, K,
          pseudo_matrix(R, K[1 1 0; 0 0 1], [inv(a), U]))
    test_local_comparisons(M, P*M, P)
    @test lattice_with_local_conditions(M, [P], [inv(a)^2*M]) == inv(a)^2*M
    if Q !== nothing
      b = fractional_ideal(Q)
      N, T = (inv(a)^2*b^4)*M, (a^5*b^3)*M
      L = lattice_with_local_conditions(M, [P, Q], [N, T])
      @test L == (inv(a)^2*b^3)*M
      @test is_equal_locally(L, N, P)
      @test is_equal_locally(L, T, Q)
      @test lattice_with_local_conditions(M, [Q, P], [T, N]) == L
      @test lattice_with_local_conditions(M, [P], [N]) == inv(a)^2*M
      @test is_equal_locally(M, Q*M, P)
      @test_throws ArgumentError is_subset_locally(M, M, P*Q)
    end
    @test_throws ArgumentError is_equal_locally(M, M, ideal(R, zero(R)))
    @test_throws ArgumentError is_equal_locally(M, M, one(R))
  end

  K, a = quadratic_field(-5)
  R = maximal_order(K)
  P = ideal(R, 2, R(1 + a))
  @test !is_principal(P)
  Q = first(prime_decomposition(R, 3))[1]
  test_dedekind_local(R, K, P, Q)
  R = maximal_order(Hecke.GenOrd(ZZ, K))
  P = first(prime_decomposition(R, ZZ(2)))[1]
  Q = first(prime_decomposition(R, ZZ(3)))[1]
  test_dedekind_local(R, K, P, Q)

  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                        cached = false)
  R = finite_maximal_order(K)
  P = first(prime_decomposition(R, base_ring(R)(t)))[1]
  Q = first(prime_decomposition(R, base_ring(R)(t + 1)))[1]
  test_dedekind_local(R, K, P, Q)
  R = infinite_maximal_order(K)
  P = first(prime_decomposition(R, base_ring(R)(inv(t))))[1]
  test_dedekind_local(R, K, P)
end
