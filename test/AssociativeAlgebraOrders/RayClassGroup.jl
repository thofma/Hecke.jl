# Etale ray class groups use places on the fields of the actual projections.
@testset "Ray class groups of maximal etale orders" begin
  table = [i == j == k ? QQ(1) : QQ(0)
           for i in 1:2, j in 1:2, k in 1:2]
  A = StructureConstantAlgebra(QQ, table)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  e, f = basis(A)
  g = twosided_ideal(O, 5*e + f)
  G, m = ray_class_group(g; GRH = false)
  @test elementary_divisors(G) == [2]
  @test all(x -> preimage(m, m(x)) == x, G)
  @test preimage(m, twosided_ideal(O, 2*e + f)) == G[1]
  @test_throws ArgumentError preimage(m, g)
  @test_throws ArgumentError ray_class_group(twosided_ideal(O, e))

  function places(pi)
    @test domain(pi) === A
    @test pi(preimage(pi, one(codomain(pi)))) == one(codomain(pi))
    return isone(pi(e)) ? real_places(codomain(pi)) : nothing
  end
  H, n = ray_class_group(g; infinite_places = places)
  @test elementary_divisors(H) == [4]
  @test all(x -> preimage(n, n(x)) == x, H)
  I = twosided_ideal(O, 2*e + f)
  c = @inferred preimage(n, I)
  @test order(c) == 4
  factored = Hecke.FacElem(Dict(I => ZZ(-1)))
  representative = @inferred n(c)
  @test Hecke.order(parent(representative)) === O
  @test (@inferred preimage(n, representative)) == c
  @test (@inferred preimage(n, factored)) == -c
  @test preimage(n, twosided_ideal(O, 1)) == zero(H)
  @test all(t -> base_ring(first(t)) === O, m(G[1]))

  S = AlgebraOrders.order(A, ZZ, [one(A), 5*e])
  @test_throws ArgumentError ray_class_group(twosided_ideal(S, 1))
end

@testset "Ray class group of a zero-dimensional order" begin
  rings = (algebra_order_test_rings()...,
           ((R, K, p) for (R, K, _, p) in
             algebra_order_dedekind_test_rings())...)
  for (R, K, _) in rings
    O = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    g = twosided_ideal(O, 1)
    G, m = ray_class_group(g;
      infinite_places = _ -> error("There are no field components"))
    @test order(G) == 1
    @test preimage(m, m(zero(G))) == zero(G)
    @test preimage(m, g) == zero(G)
  end
end

@testset "Unit modulus over a quadratic number field" begin
  K, _ = quadratic_field(-5)
  A = associative_algebra(defining_polynomial(K))
  B = associative_algebra(first(polynomial_ring(QQ, "x"))([0, 1]))
  C, maps = direct_product(A, B)
  O = maximal_order(AlgebraOrders.order(C, ZZ, basis(C)))
  g = twosided_ideal(O, maps[1](one(A)) + 5*maps[2](one(B)))
  G, m = ray_class_group(g)
  @test elementary_divisors(G) == [2, 2]
  @test all(x -> preimage(m, m(x)) == x, G)
end

@testset "Native number-field model" begin
  K, _ = quadratic_field(-5)
  A, _ = structure_constant_algebra(K)
  O = maximal_order(AlgebraOrders.order(A, ZZ, basis(A)))
  native_fields = typeof(K)[]
  function places(pi)
    push!(native_fields, codomain(pi))
    return nothing
  end
  G, m = ray_class_group(twosided_ideal(O, 1); infinite_places = places)
  @test only(native_fields) === K
  @test elementary_divisors(G) == [2]
  @test all(x -> preimage(m, m(x)) == x, G)
end

@testset "Native function-field component orders" begin
  K, t = rational_function_field(GF(5), "t")
  _, x = polynomial_ring(K, "x")
  A = associative_algebra(x^2 - t)
  for R in (parent(numerator(t)), localization(K, degree))
    O = maximal_order(AlgebraOrders.any_order(A, R))
    g = twosided_ideal(O, 1)
    D = Hecke.product_decomposition(O)
    P = only(Hecke.components(D))
    @test base_ring(P) === R
    @test base_field(Hecke.field(P)) === K
    if R isa PolyRing
      G, m = ray_class_group(g)
      @test is_trivial(G)
      @test preimage(m, g) == zero(G)
      @test is_trivial(locally_free_class_group(O))
    else
      for compute in (() -> ray_class_group(g), () -> locally_free_class_group(O))
        err = try
          compute()
        catch e
          e
        end
        @test err isa MethodError && err.f === ray_class_group
      end
    end
  end
end
