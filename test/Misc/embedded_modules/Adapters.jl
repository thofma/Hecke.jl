# Field-order adapters preserve native elements and exact ideal modules.
@testset "Field order and ideal adapters" begin
  function test_field_order_adapter(O, R, p)
    M = @inferred Hecke.underlying_module(O, R)
    @test (@inferred Hecke.underlying_module(O, R)) === M
    @test Hecke.ring(M) === R
    @test Hecke.overstructure(M) === Hecke.field(O)
    for m in Hecke.gens(M)
      x = Hecke.EmbeddedModules._order_element(O, m)
      @test parent(x) === O
      @test Hecke.field(O)(x) == Hecke.elem_in_field(m)
      @test (@inferred Hecke.elem_in_module(x, R)) == m
      @test parent(Hecke.elem_in_module(x, R)) === M
    end
    if R === base_ring(O)
      @test (@inferred Hecke.underlying_module(O)) === M
      @test Hecke.elem_in_module(one(O)) == Hecke.elem_in_module(one(O), R)
    end
    for I in (ideal(O, zero(O)), ideal(O, one(O)),
              ideal(O, O(Hecke.field(O)(p))))
      N = @inferred Hecke.underlying_module(I, R)
      @test issubset(N, M)
      @test Hecke.EmbeddedModules._ideal_from_module(O, N) == I
      @test Hecke.underlying_module(
        Hecke.EmbeddedModules._ideal_from_module(O, N), R) == N
      @test Hecke.EmbeddedModules._fractional_ideal_from_module(
        O, N) == fractional_ideal(I)
      @test Hecke.EmbeddedModules._fractional_ideal_from_module(O, N) isa
            Hecke.fractional_ideal_type(O)
    end
    Q = fractional_ideal(O, [inv(Hecke.field(O)(p))])
    N = @inferred Hecke.underlying_module(Q, R)
    @test issubset(M, N)
    @test !issubset(N, M)
    @test Hecke.EmbeddedModules._fractional_ideal_from_module(O, N) == Q
    Z = fractional_ideal(ideal(O, zero(O)))
    @test iszero(rank(Hecke.underlying_module(Z, R)))
    @test Hecke.EmbeddedModules._fractional_ideal_from_module(
      O, Hecke.underlying_module(Z, R)) == Z
  end

  K, a = quadratic_field(-5)
  O = maximal_order(K)
  test_field_order_adapter(O, ZZ, QQ(2))
  test_field_order_adapter(O, O, K(2))
  I = ideal(O, 2, O(a + 1))
  M = Hecke.underlying_module(O)
  N = Hecke.underlying_module(I)
  @test gen(module_index(N, M)) == norm(I)
  @test Hecke.EmbeddedModules._ideal_from_module(O, N) == I
  @test N != Hecke.underlying_module(ideal(O, 2))
  S = maximal_order(Hecke.GenOrd(ZZ, K))
  test_field_order_adapter(S, ZZ, QQ(2))
  test_field_order_adapter(O, S, K(2))
  test_field_order_adapter(S, S, K(2))
  J = first(prime_decomposition(S, ZZ(2)))[1]
  @test Hecke.EmbeddedModules._ideal_from_module(
    S, Hecke.underlying_module(J)) == J

  _, x = polynomial_ring(K, "x")
  L, _ = number_field(x^2 - 2, "b")
  P = integral_closure(O, L)
  J = ideal(P, fractional_ideal(I))
  B = basis_pmatrix(P)
  perm = reverse(1:nrows(B))
  P2 = Hecke.order(L, pseudo_matrix(matrix(B)[perm, :],
                                   Hecke.coefficient_ideals(B)[perm]))
  @test Hecke.underlying_module(P2) == Hecke.underlying_module(P)
  @test all(Hecke.elem_in_field(m) in P2 for m in
            Hecke.gens(Hecke.underlying_module(P2)))
  for R in (O, S)
    test_field_order_adapter(P, R, K(2))
    N = Hecke.underlying_module(J, R)
    @test issubset(N, Hecke.underlying_module(P, R))
    @test Hecke.EmbeddedModules._ideal_from_module(P, N) == J
    Q = fractional_ideal(P, [inv(L(2))])
    @test Hecke.EmbeddedModules._fractional_ideal_from_module(
      P, Hecke.underlying_module(Q, R)) == Q
    Q = inv(L(2))*fractional_ideal(J)
    @test Hecke.EmbeddedModules._fractional_ideal_from_module(
      P, Hecke.underlying_module(Q, R)) == Q
  end

  kt, t = rational_function_field(GF(5), :t; cached = false)
  F, b = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                         cached = false)
  for (T, p) in ((finite_maximal_order(F), t),
                 (infinite_maximal_order(F), inv(t)))
    test_field_order_adapter(T, base_ring(T), p)
    test_field_order_adapter(T, T, F(p))
    Q = first(prime_decomposition(T, base_ring(T)(p)))[1]
    @test Hecke.EmbeddedModules._ideal_from_module(
      T, Hecke.underlying_module(Q)) == Q
  end

  B = Hecke.embedded_module(ZZ, QQ, QQ[1 0]; overstructure = K)
  @test_throws ArgumentError Hecke.EmbeddedModules._ideal_from_module(O, B)
  @test_throws ArgumentError Hecke.EmbeddedModules._fractional_ideal_from_module(
    O, B)
  Q, _ = quadratic_field(2)
  @test_throws ArgumentError Hecke.EmbeddedModules._order_element(
    maximal_order(Q), first(Hecke.gens(M)))
  @test_throws ArgumentError Hecke.underlying_module(P, maximal_order(Q))
  @test_throws MethodError Hecke.order_type(typeof(F), ZZRing)
end
