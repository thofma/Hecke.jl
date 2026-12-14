# Native component projections and assembly identify the order and its ideals.
@testset "Products of maximal etale orders" begin
  function test_order_product(O, p)
    D = @inferred Hecke.product_decomposition(O)
    @test (@inferred Hecke.product_decomposition(O)) === D
    @test Hecke.order(D) === O
    S = Hecke.components(D)
    @test all(is_maximal, S)
    @test all(P -> base_ring(P) === base_ring(O), S)
    A = Hecke.product_decomposition(Hecke.Field, algebra(O))
    @test length(S) == length(Hecke.components(A))
    @test all(Hecke.field(P) === F for (P, F) in
              zip(S, Hecke.components(A)))
    xs = [O(x) for x in Hecke.gens(Hecke.underlying_module(O))]
    for x in [zero(O); one(O); xs]
      @test (@inferred Hecke.assemble(D, decompose(D, x))) == x
    end
    Js = [ideal(P, P(Hecke.field(P)(p))) for P in S]
    I = @inferred Hecke.assemble(D, Js)
    @test (@inferred decompose(D, I)) == Js
    mixed = copy(Js)
    mixed[1] = ideal(S[1], zero(S[1]))
    @test decompose(D, Hecke.assemble(D, mixed)) == mixed
    for J in (twosided_ideal(O, zero(O)), twosided_ideal(O, one(O)), I)
      @test (@inferred Hecke.assemble(D, decompose(D, J))) == J
    end
    for i in eachindex(S)
      pi = @inferred Hecke.projection(D, i)
      @test domain(pi) === O && codomain(pi) === S[i]
      @test is_surjective(pi)
      @test image(pi) === S[i]
      @test (@inferred pi(one(O))) == one(S[i])
      @test parent(@inferred preimage(pi, one(S[i]))) === O
      @test pi(preimage(pi, one(S[i]))) == one(S[i])
      f = Hecke.projection(A, i)
      @test all(codomain(f)(pi(x)) == f(elem_in_algebra(x)) for x in xs)
      for x in xs, y in xs
        @test pi(x*y) == pi(x)*pi(y)
      end
      f = @inferred hom(O, S[i], [x => pi(x) for x in xs])
      @test all(f(x) == pi(x) for x in xs)
      @test (@inferred image(pi, I)) == Js[i]
      J = @inferred preimage(pi, Js[i])
      @test base_ring(J) === O
      parts = decompose(D, J)
      @test parts[i] == Js[i]
      @test all(isone(parts[j]) for j in eachindex(S) if i != j)
      @test (@inferred preimage(pi, ideal(S[i], one(S[i])))) ==
            twosided_ideal(O, one(O))
      @test (@inferred preimage(pi, ideal(S[i], zero(S[i])))) == kernel(pi)
      if length(S) > 1
        j = i == 1 ? 2 : 1
        if S[j] !== S[i]
          @test_throws ArgumentError preimage(pi, Js[j])
        end
      end
    end
    @test_throws ArgumentError Hecke.assemble(D, Js[1:end - 1])
    if length(S) > 1 && S[1] !== S[2]
      @test_throws ArgumentError Hecke.assemble(D, reverse(Js))
    end
  end

  for (R, K, p) in algebra_order_test_rings()
    A = StructureConstantAlgebra(K,
      [i == j == k ? one(K) : zero(K) for i in 1:2, j in 1:2, k in 1:2])
    O = AlgebraOrders.order(A, R, basis(A))
    test_order_product(O, p)
    B = matrix_algebra(K, [matrix(K, 1, 1, [inv(p)])]; isbasis = true)
    test_order_product(AlgebraOrders.order(B, R, [one(B)]), p)
  end
  for (R, K, _, p) in algebra_order_dedekind_test_rings()
    A = StructureConstantAlgebra(K,
      [i == j == k ? one(K) : zero(K) for i in 1:2, j in 1:2, k in 1:2])
    O = AlgebraOrders.order(A, R, basis(A))
    if R isa Hecke.GenOrd
      @test_throws MethodError Hecke.product_decomposition(O)
    else
      test_order_product(O, p)
    end
  end

  K, _ = quadratic_field(-5)
  L, _ = quadratic_field(2)
  A, _ = direct_product([K, L])
  O = maximal_order(AlgebraOrders.any_order(A, ZZ))
  test_order_product(O, QQ(2))
  D = Hecke.product_decomposition(O)
  @test Hecke.field.(Hecke.components(D)) == [K, L]
  pi = Hecke.projection(D, 1)
  P = codomain(pi)
  J = ideal(P, P(2))
  factored = Hecke.FacElem(Hecke.IdealSet(P), [J], [ZZ(2)])
  @test Hecke.evaluate(preimage(pi, factored)) == preimage(pi, J)^2
  Ss = Hecke.components(D)
  Js = [ideal(S, S(2)) for S in Ss]
  Fs = [Hecke.FacElem(Hecke.IdealSet(S), [J], [ZZ(i)])
        for (i, (S, J)) in enumerate(zip(Ss, Js))]
  @test Hecke.evaluate(Hecke.assemble(D, Fs)) ==
        Hecke.assemble(D, [J^i for (i, J) in enumerate(Js)])

  R = maximal_order(K)
  _, x = polynomial_ring(K, "x")
  L, _ = number_field(x^2 - 2, "b")
  A, _ = structure_constant_algebra(L)
  O = maximal_order(AlgebraOrders.any_order(A, R))
  test_order_product(O, K(2))
  @test Hecke.field(only(Hecke.components(Hecke.product_decomposition(O)))) === L

  rings = (algebra_order_test_rings()...,
           ((R, K, p) for (R, K, _, p) in
             algebra_order_dedekind_test_rings())...)
  for (R, K, _) in rings
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    D = @inferred Hecke.product_decomposition(Z)
    @test isempty(Hecke.components(D))
    @test (@inferred Hecke.assemble(D, decompose(D, zero(Z)))) == zero(Z)
    I = twosided_ideal(Z, one(Z))
    @test (@inferred Hecke.assemble(D, decompose(D, I))) == I
  end

  A = matrix_algebra(QQ, 2)
  @test_throws ArgumentError Hecke.product_decomposition(
    AlgebraOrders.order(A, ZZ, basis(A)))
  A = StructureConstantAlgebra(QQ,
    [i == j == k ? QQ(1) : QQ(0) for i in 1:2, j in 1:2, k in 1:2])
  O = AlgebraOrders.order(A, ZZ, [one(A), 2*A[2]])
  @test_throws ArgumentError Hecke.product_decomposition(O)
  D = Hecke.product_decomposition(maximal_order(O))
  pi = Hecke.projection(D, 1)
  C = codomain(pi)
  xs = [O(x) for x in Hecke.gens(Hecke.underlying_module(O))]
  f = hom(O, C, [x => pi(domain(pi)(elem_in_algebra(x))) for x in xs])
  J = ideal(C, C(2))
  @test image(f, preimage(f, J)) == J
  @test preimage(f, J)^2 != preimage(f, J^2)
  @test_throws ArgumentError preimage(f,
    Hecke.FacElem(Hecke.IdealSet(C), [J], [ZZ(2)]))
end
