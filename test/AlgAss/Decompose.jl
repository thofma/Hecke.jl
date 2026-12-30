@testset "Decomposition" begin
  F, s = rational_function_field(GF(3), :s)
  # Structure constants associated to the F-algebra E[x]/((x+1)(x+2))
  # over the purely inseparable extension E/F of degree 3.
  structure_constants = reshape(
    [1 0 0 0 0 0 0 1 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0
      0 0 0 0 1 0 0 0 0 0 0 1 0 0 0 0 0 0 1 0 0 1 0 0
      0 0 0 2*s 0 0 0 0 1 0 0 0 0 2*s 0 0 0 0 0 0 0 0 1 0
      0 0 1 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 0 1
      0 2*s 0 0 0 0 1 0 0 0 0 0 0 0 0 2*s 1 0 0 0 0 0 0 0
      0 0 0 0 0 2*s 0 0 0 0 1 0 0 0 0 0 0 0 0 2*s 1 0 0 0
      0 0 0 0 1 0 0 0 0 0 0 1 0 0 0 0 0 0 1 0 0 1 0 0
      0 0 0 2*s 0 0 0 0 1 0 0 0 0 2*s 0 0 0 0 0 0 0 0 1 0
      2*s 0 0 0 0 0 0 2*s 0 0 0 0 0 0 2*s 0 0 2*s 0 0 0 0 0 0],
    (6, 6, 6))
  A = structure_constant_algebra(F, structure_constants)
  @test !is_separable(A)
  B = first(Hecke._separable_subalgebra(A))
  @test dim(B) == 2
  @test is_separable(B)

  (A1, i1), (A2, i2) = Hecke._dec_com_gen(A)
  @test i1(one(A1)) * i2(one(A2)) == zero(A)
  @test i1(one(A1)) + i2(one(A2)) == one(A)
  @test dim(A1) + dim(A2) == dim(A)

end

# Known inseparable field models give products without a primitive-element search.
@testset "Products with a native inseparable field model" begin
  F, t = rational_function_field(GF(3), "t")
  _, x = polynomial_ring(F, "x")
  K, _ = function_field(x^3 - t)
  A, _ = structure_constant_algebra(K)
  @test !is_separable(A)
  D = @inferred Hecke.product_decomposition(Hecke.Field, A)
  @test only(Hecke.components(D)) === K
  @test (@inferred Hecke.product_decomposition(Hecke.Field, A)) === D
  p = @inferred Hecke.projection(D, 1)
  @test p(one(A)) == one(K)
  @test p(A[2]) == gen(K)
  for a in basis(A), b in basis(A)
    @test p(a*b) == p(a)*p(b)
  end
  for a in basis(A)
    values = @inferred decompose(D, a)
    @test (@inferred Hecke.assemble(D, values)) == a
  end

  C = Hecke.central_simple_decomposition(A)
  E = Hecke.component(C, p)
  q = Hecke.projection(C, 1)
  @test q isa Hecke.AlgAssHom
  @test Hecke.projection(C, 1) === q
  @test Hecke.center_projection(C, 1) === p
  @test domain(q) === A && codomain(q) === E && base_ring(E) === K
  @test preimage(q, one(E)) == one(A)
  for a in basis(A)
    @test q(a) == p(a)*one(E)
    @test preimage(q, q(a)) == a
  end
  for c in basis(K), b in basis(E)
    y = c*b
    @test q(preimage(q, y)) == y
  end
end

# Native field products preserve ring operations and reconstruct their source.
@testset "Product decompositions into native fields" begin
  _, x = polynomial_ring(QQ, "x")
  AQ = associative_algebra((x - 1)*(x^2 - 2)*(x^2 - 3))
  K, _ = quadratic_field(2)
  _, x = polynomial_ring(K, "x")
  AK = associative_algebra((x - 1)*(x^2 - 3))
  L, _ = number_field(x^2 - 5, "b")
  _, x = polynomial_ring(L, "x")
  AL = associative_algebra((x - 1)*(x^2 - 7))
  F, t = rational_function_field(GF(3), "t")
  _, x = polynomial_ring(F, "x")
  AF = associative_algebra((x - 1)*(x^2 - t))
  E, _ = function_field(x^2 - t)
  _, x = polynomial_ring(E, "x")
  AE = associative_algebra((x - 1)*(x + 1))
  AE1 = matrix_algebra(E, [matrix(E, 1, 1, [E(2)])]; isbasis = true)
  H, s = rational_function_field(QQ, "s")
  _, x = polynomial_ring(H, "x")
  AH = associative_algebra((x - 1)*(x^2 - s))
  AM = matrix_algebra(QQ, [QQ[1 0; 0 1], QQ[0 0; 0 1]]; isbasis = true)
  AG = group_algebra(QQ, abelian_group([2]))
  for (A, k, degrees) in ((AQ, QQ, [1, 2, 2]), (AK, K, [1, 2]),
                          (AL, L, [1, 2]), (AF, F, [1, 2]),
                          (AH, H, [1, 2]), (AM, QQ, [1, 1]),
                          (AG, QQ, [1, 1]))
    D = @inferred Hecke.product_decomposition(Hecke.Field, A)
    @test (@inferred Hecke.product_decomposition(Hecke.Field, A)) === D
    @test algebra(D) === A
    fields = Hecke.components(D)
    @test sort(degree.(fields)) == degrees
    @test all(C -> C !== k && base_field(C) === k, fields)
    @test (@inferred Hecke.assemble(D, zero.(fields))) == zero(A)
    @test (@inferred Hecke.assemble(D, one.(fields))) == one(A)
    for x in basis(A)
      values = @inferred decompose(D, x)
      @test (@inferred Hecke.assemble(D, values)) == x
    end
    for i in eachindex(fields)
      C = fields[i]
      p = @inferred Hecke.projection(D, i)
      @test domain(p) === A && codomain(p) === C
      @test (@inferred p(one(A))) == one(C)
      for x in basis(A), y in basis(A)
        @test p(x*y) == p(x)*p(y)
      end
      for x in basis(C)
        values = zero.(fields)
        values[i] = x
        z = @inferred Hecke.assemble(D, values)
        @test (@inferred decompose(D, z)) == values
      end
      y = one(C) + gen(C)
      @test p(@inferred preimage(p, y)) == y
      @test_throws ArgumentError p(zero(zero_algebra(k)))
      wrong = one(k)
      @test_throws ArgumentError preimage(p, wrong)
      values = Any[zero(B) for B in fields]
      values[i] = wrong
      @test_throws ArgumentError Hecke.assemble(D, values)
    end
    @test_throws ArgumentError Hecke.assemble(D, zero.(fields)[1:end - 1])

    Z = zero_algebra(k)
    E0 = @inferred Hecke.product_decomposition(Hecke.Field, Z)
    @test Hecke.product_decomposition(Hecke.Field, Z) === E0
    @test isempty(Hecke.components(E0))
    values = @inferred decompose(E0, zero(Z))
    @test isempty(values)
    @test (@inferred Hecke.assemble(E0, values)) == zero(Z)
  end

  for A in (AE, AE1)
    @test_throws MethodError Hecke.product_decomposition(Hecke.Field, A)
  end
  Z = zero_algebra(E)
  D0 = @inferred Hecke.product_decomposition(Hecke.Field, Z)
  @test isempty(Hecke.components(D0))
  @test (@inferred Hecke.assemble(D0, decompose(D0, zero(Z)))) == zero(Z)

  K1, _ = quadratic_field(2)
  K2, _ = quadratic_field(3)
  A, _ = direct_product([K1, K2])
  D = @inferred Hecke.product_decomposition(Hecke.Field, A)
  @test Hecke.components(D)[1] === K1
  @test Hecke.components(D)[2] === K2
  for x in basis(A)
    @test Hecke.assemble(D, decompose(D, x)) == x
  end

  for A in (AM, AG)
    D = Hecke.product_decomposition(Hecke.Field, A)
    B, m = StructureConstantAlgebra(A)
    E = @inferred Hecke.product_decomposition(Hecke.Field, B)
    @test degree.(Hecke.components(E)) == [1, 1]
    @test all(K === L for (K, L) in zip(Hecke.components(D),
                                       Hecke.components(E)))
    for x in basis(B)
      @test decompose(E, x) == decompose(D, m(x))
      @test Hecke.assemble(E, decompose(E, x)) == x
    end
  end

  @test_throws ArgumentError Hecke.product_decomposition(
    Hecke.Field, matrix_algebra(QQ, 2))
  _, x = polynomial_ring(QQ, "x")
  @test_throws ArgumentError Hecke.product_decomposition(
    Hecke.Field, associative_algebra(x^2))
end

# Cached projections and sections identify the ideals cut out by the center.
@testset "Central simple decomposition" begin
  function test_component_projection(A, D, i)
    Z, ZtoA = center(A)
    DZ = Hecke.product_decomposition(Hecke.Field, Z)
    pi = Hecke.center_projection(D, i)
    E = Hecke.component(D, i)
    p = Hecke.projection(D, i)
    @test pi === Hecke.projection(DZ, i)
    @test p isa Hecke.AlgAssHom
    @test Hecke.projection(D, i) === p
    @test base_ring(E) === codomain(pi)
    @test Hecke.component(D, pi) === E
    @test domain(p) === A && codomain(p) === E
    @test is_simple(E) && is_central(E)
    @test first(basis(E)) == one(E)
    @test p(one(A)) == one(E)
    e = ZtoA(preimage(pi, one(codomain(pi))))
    @test preimage(p, one(E)) == e
    for z in basis(Z)
      @test p(ZtoA(z)) == pi(z)*one(E)
    end
    for x in basis(A), y in basis(A)
      @test p(x*y) == p(x)*p(y)
    end
    for a in basis(A)
      @test preimage(p, p(a)) == e*a
    end
    for b in basis(E), c in basis(p.context)
      y = c*b
      @test p(preimage(p, y)) == y
    end
    return E
  end

  K, _ = quadratic_field(5)
  A, _ = direct_product(K, K)
  D = Hecke.central_simple_decomposition(A)
  @test isempty(D.component_projections)
  E1 = test_component_projection(A, D, 1)
  E2 = test_component_projection(A, D, 2)
  @test E1 !== E2
  @test base_ring(E1) === base_ring(E2) === K

  M, _ = Hecke.restrict_scalars(matrix_algebra(K, 2), QQ)
  B = direct_product(M, A; task = :none)
  DB = Hecke.central_simple_decomposition(B)
  dims = Int[]
  for i in eachindex(Hecke.components(DB.center_decomposition))
    E = test_component_projection(B, DB, i)
    push!(dims, dim(E))
  end
  @test sort(dims) == [1, 1, 4]

  A_other, _ = direct_product(K, K)
  other = Hecke.central_simple_decomposition(A_other)
  other_pi = Hecke.center_projection(other, 1)
  @test_throws ArgumentError Hecke.component(D, other_pi)

  D0 = Hecke.central_simple_decomposition(zero_algebra(QQ))
  @test_throws BoundsError Hecke.center_projection(D0, 1)
  @test_throws BoundsError Hecke.component(D0, 1)
  @test_throws BoundsError Hecke.projection(D0, 1)

  _, x = polynomial_ring(QQ, "x")
  @test_throws ArgumentError Hecke.central_simple_decomposition(
    associative_algebra(x^2))
end

# Factory decompositions preserve simple factors, product operations, and parents.
@testset "Product decomposition construction" begin
  K, _ = quadratic_field(2)
  F, _ = rational_function_field(GF(3), "t")
  for k in (QQ, GF(2), GF(3), GF(2, 2), K, F)
    M = matrix_algebra(k, 2)
    B = first(StructureConstantAlgebra(M))
    C = first(StructureConstantAlgebra(matrix_algebra(k, 1)))
    A = direct_product(B, C; task = :none)
    D = @inferred Hecke.product_decomposition(A)
    @test (@inferred Hecke.product_decomposition(A)) === D
    @test algebra(D) === A
    factors = Hecke.components(D)
    @test sort(dim.(factors)) == [1, 4]
    @test sum(dim, factors) == dim(A)
    for i in eachindex(factors)
      @test is_simple(factors[i])
      p = @inferred Hecke.projection(D, i)
      @test domain(p) === A && codomain(p) === factors[i]
      @test p(one(A)) == one(factors[i])
      for x in basis(A), y in basis(A)
        @test p(x*y) == p(x)*p(y)
      end
      for x in basis(factors[i])
        values = zero.(factors)
        values[i] = x
        z = @inferred Hecke.assemble(D, values)
        @test (@inferred decompose(D, z)) == values
      end
    end
    for x in basis(A)
      values = @inferred decompose(D, x)
      @test (@inferred Hecke.assemble(D, values)) == x
    end

    E = @inferred Hecke.product_decomposition(M)
    @test length(Hecke.components(E)) == 1
    for x in basis(M)
      values = @inferred decompose(E, x)
      @test (@inferred Hecke.assemble(E, values)) == x
    end

    Z = zero_algebra(k)
    E0 = @inferred Hecke.product_decomposition(Z)
    @test (@inferred Hecke.product_decomposition(Z)) === E0
    @test isempty(Hecke.components(E0))
    values = @inferred decompose(E0, zero(Z))
    @test isempty(values)
    @test (@inferred Hecke.assemble(E0, values)) == zero(Z)
  end

  Q = quaternion_algebra(QQ, -1, -1)
  D = @inferred Hecke.product_decomposition(Q)
  @test is_simple(only(Hecke.components(D)))
  @test Hecke.product_decomposition(Q) === D
  dec = decompose(Q)
  @test first(only(dec)) === only(Hecke.components(D))
  @test decompose(Q) === dec
  for x in basis(Q)
    @test Hecke.assemble(D, decompose(D, x)) == x
  end

  G = group_algebra(QQ, abelian_group([2]))
  D = @inferred Hecke.product_decomposition(G)
  @test length(Hecke.components(D)) == 2
  for x in basis(G)
    values = @inferred decompose(D, x)
    @test (@inferred Hecke.assemble(D, values)) == x
  end

  A = matrix_algebra(QQ, [QQ[1 0; 0 1], QQ[0 0; 0 1]]; isbasis = true)
  D = @inferred Hecke.product_decomposition(A)
  @test dim.(Hecke.components(D)) == [1, 1]
  for x in basis(A)
    @test Hecke.assemble(D, decompose(D, x)) == x
  end

  _, x = polynomial_ring(QQ, "x")
  @test_throws ArgumentError Hecke.product_decomposition(associative_algebra(x^2))
  A = StructureConstantAlgebra(QQ, reshape(QQFieldElem[0], 1, 1, 1))
  @test_throws ArgumentError Hecke.product_decomposition(A)
end

# Product coordinates preserve ring operations and reconstruct their source.
@testset "Product decomposition operations" begin
  K, _ = quadratic_field(2)
  F, _ = rational_function_field(GF(3), "t")
  for k in (QQ, GF(3), K, F)
    B = first(StructureConstantAlgebra(matrix_algebra(k, 2)))
    C = first(StructureConstantAlgebra(matrix_algebra(k, 1)))
    A, projections = direct_product(B, C; task = :prod)
    D = @inferred Hecke.ProductDecomposition(A, [B, C], projections)
    @test (@inferred algebra(D)) === A
    @test (@inferred Hecke.components(D)) == [B, C]
    for i in 1:2
      p = @inferred Hecke.projection(D, i)
      @test domain(p) === A
      @test codomain(p) === Hecke.components(D)[i]
      @test p(one(A)) == one(codomain(p))
    end

    xs = [B(k.([1, 2, 3, 4])), C(k.([2]))]
    ys = [B(k.([0, 1, 0, 0])), C(k.([3]))]
    x = @inferred Hecke.assemble(D, xs)
    y = @inferred Hecke.assemble(D, ys)
    @test (@inferred decompose(D, x)) == xs
    @test decompose(D, y) == ys
    @test decompose(D, x + y) == [xs[i] + ys[i] for i in 1:2]
    @test decompose(D, x*y) == [xs[i]*ys[i] for i in 1:2]
    @test Hecke.assemble(D, [zero(B), zero(C)]) == zero(A)
    @test Hecke.assemble(D, [one(B), one(C)]) == one(A)
    for z in basis(A)
      @test Hecke.assemble(D, decompose(D, z)) == z
    end

    other = direct_product(B, C; task = :none)
    @test_throws ArgumentError decompose(D, one(other))
    @test_throws ArgumentError Hecke.assemble(D, reverse(xs))
    @test_throws ArgumentError Hecke.assemble(D, xs[1:1])
    @test_throws ArgumentError Hecke.assemble(D, [xs; xs])
    @test_throws BoundsError Hecke.projection(D, 0)
    @test_throws BoundsError Hecke.projection(D, 3)

    M = matrix_algebra(k, 2)
    E = Hecke.ProductDecomposition(M, [M], [Hecke.id_hom(M)])
    for z in basis(M)
      @test (@inferred decompose(E, z)) == [z]
      @test (@inferred Hecke.assemble(E, [z])) == z
    end

    Z = zero_algebra(k)
    E0 = @inferred Hecke.ProductDecomposition(Z, typeof(B)[],
                                             eltype(projections)[])
    zs = @inferred decompose(E0, zero(Z))
    @test isempty(zs)
    @test (@inferred Hecke.assemble(E0, zs)) == zero(Z)
    @test_throws ArgumentError Hecke.assemble(E0, [one(B)])
  end

  A = matrix_algebra(QQ, [QQ[1 0; 0 1], QQ[0 0; 0 1]]; isbasis = true)
  B = first(StructureConstantAlgebra(matrix_algebra(QQ, 1)))
  p = hom(A, B, QQ[1; 0;;], QQ[1 -1])
  q = hom(A, B, QQ[1; 1;;], QQ[0 1])
  D = Hecke.ProductDecomposition(A, [B, B], [p, q])
  @test Hecke.assemble(D, [one(B), zero(B)]) == A(QQ[1 0; 0 0])
  @test Hecke.assemble(D, [zero(B), one(B)]) == A(QQ[0 0; 0 1])
  for z in basis(A)
    @test Hecke.assemble(D, decompose(D, z)) == z
  end
end
