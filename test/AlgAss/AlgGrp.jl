@testset "Group algebras" begin
  G = small_group(8, 4)
  A = GroupAlgebra(QQ, G)
  @test sprint(show, MIME"text/plain"(), A) isa String
  @test sprint(show, A) isa String

  # Test explicit representations, automatic selection, and caching.
  @testset "Representation" begin
    local G, A
    for G in (small_group(6, 1), abelian_group([2, 2]))
      for sparse in (false, true)
        A = group_algebra(QQ, G; sparse)
        @test Hecke._is_sparse(A) == sparse
        @test group_algebra(QQ, G; sparse) === A
        @test group_algebra(QQ, G; sparse, cached = false) !== A
      end
      @test group_algebra(QQ, G) === group_algebra(QQ, G; sparse = false)
    end

    for (n, sparse) in ((999, false), (1000, true), (0, true))
      G = abelian_group([n])
      A = group_algebra(QQ, G)
      @test Hecke._is_sparse(A) == sparse
      @test A === group_algebra(QQ, G; sparse)
    end

    G = abelian_group([1000])
    @test !Hecke._is_sparse(group_algebra(QQ, G; sparse = false))
  end

  @testset "Sparse group algebra construction and addition" begin
    # Check coefficient inputs and the addition used in matrix multiplication.
    local G = abelian_group([4])
    D = group_algebra(ZZ, G; sparse = false, cached = false)
    B = group_algebra(ZZ, G; sparse = true, cached = false)
    c = ZZRingElem[1, 0, 0, 0]
    @test D(c) == one(D)
    @test_throws ArgumentError B(c)
    @test_throws ArgumentError B([0, 0, 0, 0]; copy = true)
    @test_throws ArgumentError elem_type(B)(B, c)
    C = group_algebra(ZZ, abelian_group([0]))
    @test_throws ArgumentError C(ZZRingElem[])
    @test B(sparse_row(ZZ, 1, ZZ(1))) == one(B)
    b = B(G[1])
    row = matrix(B, 1, 2, [one(B), b])
    col = matrix(B, 2, 1, [b, one(B)])
    @test (row * col)[1, 1] == b + b
  end

  @testset "Sparse, finite group" begin
    # Sparse elements support the finite-dimensional API of dense ones.
    local G = small_group(6, 1)
    for R in (QQ, residue_ring(ZZ, 4)[1])
      D = group_algebra(R, G; sparse = false, cached = false)
      B = group_algebra(R, G; sparse = true, cached = false)
      for g in G
        x = 3 * D(g) + D(one(G))
        y = 3 * B(g) + B(one(G))
        @test tr(y) == tr(x)
      end
      g = gens(G)[1]
      for z in (3 * D(g) + D(one(G)), 3 * B(g) + B(one(G)))
        @test coeff(z, g) == 3
        @test coeff(z, gens(G)[2]) == 0
        @test Set(support(z)) == Set([g, one(G)])
        @test Set(coefficients_and_support(z)) ==
              Set([(R(3), g), (R(1), one(G))])
        @test augmentation(z) == 4
      end
      @test isempty(support(zero(D))) && isempty(support(zero(B)))
      a = 2 * B(gens(G)[1]) + B(gens(G)[2])
      for g in G
        h = 3 * B(g)
        @test divexact(a * h, h, :right) == a
        @test divexact(h * a, h, :left) == a
      end
      @test rand(B, 1:1) == sum(B(g) for g in G)
      @test parent(@inferred rand(rng, B, -2:2)) === B
    end
    B = group_algebra(residue_ring(ZZ, 4)[1], G; sparse = true, cached = false)
    @test parent(@inferred rand(rng, B)) === B
  end

  @testset "Homomorphisms induced by group maps" begin
    # Check inference, coincident images, and maps without a finite basis.
    local G = abelian_group([4])
    H = abelian_group([2])
    g, h = G[1], H[1]
    m = hom(G, H, [h])
    for R in (ZZ, QQ), source_sparse in (false, true)
      for target_sparse in (false, true)
        D = group_algebra(R, G; sparse = source_sparse, cached = false)
        C = group_algebra(R, H; sparse = target_sparse, cached = false)
        f = @inferred hom(D, C, m)
        @test domain(f) === D
        @test codomain(f) === C
        @test f(zero(D)) == zero(C)
        @test f(one(D)) == one(C)
        @test f(D(g)) == C(h)
        a = D(zero(G) => 1, g => 2, 2*g => 3, 3*g => -2)
        @test f(a) == 4*one(C)
        @test f(a*D(g)) == f(a)*f(D(g))
        if source_sparse || target_sparse
          @test_throws ArgumentError f(one(C))
          @test_throws ArgumentError inv(f)
        end
      end
    end

    G = abelian_group([0])
    g = G[1]
    D = group_algebra(ZZ, G; sparse = true, cached = false)
    f = @inferred hom(D, D, hom(G, G, [2*g]))
    @test f(D(g => 2, -g => -3)) == D(2*g => 2, -2*g => -3)
    @test compose(f, f)(D(g)) == D(4*g)
    @test_throws ArgumentError Hecke.compose_and_squash(f, f)
  end

  @testset "Multiplication by group elements" begin
    local G, A
    G = small_group(6, 1)
    x, y = first((x, y) for x in G for y in G if x*y != y*x)
    for sparse in (false, true), R in (ZZ, QQ, residue_ring(ZZ, 6)[1]), c in (ZZ(2), ZZ(2)^200)
      A = group_algebra(R, G; sparse = sparse, cached = false)
      a = A(x => c, y => -3, one(G) => 1)
      @test a*y == a*A(y)
      @test y*a == A(y)*a
      @test a*y != y*a
      for s in (0, 1, -1, 3)
        p = A(y => s)
        @test a*p == A(x*y => c*s, y*y => -3*s, y => s)
        @test p*a == A(y*x => s*c, y*y => -3*s, y => s)
        @test A(x => c)*p == A(x*y => c*s)
      end
      @test a*one(G) == one(G)*a == a
      @test iszero(zero(A)*y)
      @test iszero(y*zero(A))

      # Products must not share mutable coefficients with their input.
      for b in (a*y, y*a)
        if sparse
          b.coeffs_sparse.values[1] = zero!(b.coeffs_sparse.values[1])
        else
          zero!(b)
        end
        @test a == A(x => c, y => -3, one(G) => 1)
      end
      @test_throws ArgumentError a*one(small_group(4, 2))
      @test_throws ArgumentError one(small_group(4, 2))*a
    end

    for G in (abelian_group([2, 3]), abelian_group([0]))
      g = gens(G)[1]
      for sparse in (false, true)
        !is_finite(G) && !sparse && continue
        A = group_algebra(ZZ, G; sparse = sparse, cached = false)
        a = A(zero(G) => 2, g => -3)
        @test a*g == g*a == a*A(g)
      end
    end
  end

  @testset "Regular matrix algebra" begin
    B, BtoA = Hecke.regular_matrix_algebra(A)

    @test dim(B) == dim(A)

    for i = 1:dim(A)
      for j = 1:dim(A)
        @test BtoA(B[i])*BtoA(B[j]) == BtoA(B[i]*B[j])
        @test (BtoA\A[i])*(BtoA\A[j]) == BtoA\(A[i]*A[j])
      end
    end
  end

  @testset "Generators" begin
    g, full_basis, v = gens(A, Val(true))

    @test length(full_basis) == dim(A)

    M = zero_matrix(QQ, dim(A), dim(A))
    for i = 1:dim(A)
      Hecke.elem_to_mat_row!(M, i, full_basis[i])
    end
    @test rank(M) == dim(A)

    for i = 1:dim(A)
      b = full_basis[i]
      a = one(A)
      for (j, k) in v[i]
        a *= g[j]^k
      end
      @test b == a
    end
  end

  @testset "Vector space dimension" begin
    G1 = abelian_group(2,3)
    G2 = abelian_group(0)
    R1 = group_algebra(QQ, G1)
    R2 = group_algebra(QQ, G2)
    @test vector_space_dim(R1) == 6
    @test_throws Hecke.InfiniteDimensionError vector_space_dim(R2)
  end

  @testset "Decomposition for abelian group algebras" begin
    G = abelian_group([2,4,6])
    QG = QQ[G]
    d = decompose(QG)
    idem = [y(one(x)) for (x, y) in d]
    @test isone(sum(idem))
    @test all(e^2 == e for e in idem)
    @test all(is_simple(x) for (x, _) in d)

    G = abelian_group([2,4,6])
    F = GF(5)
    QG = F[G]
    d = decompose(QG)
    idem = [y(one(x)) for (x, y) in d]
    @test isone(sum(idem))
    @test all(e^2 == e for e in idem)
    @test all(is_simple(x) for (x, _) in d)
  end

  @testset "Refined Wedderburn decomposition" begin
    G = small_group(8, 3)
    QG = QQ[G]
    Hecke._assert_has_refined_wedderburn_decomposition(QG)
    C = decompose(QG)
    for (B, _) in C
      @test isdefined(B, :isomorphic_full_matrix_algebra)
      M, f = B.isomorphic_full_matrix_algebra
      @test f(one(B)) == one(M)
      @test f(zero(B)) == zero(M)
      for i in 1:100
        a = rand(B, -1:1)
        b = rand(B, -1:1)
        @test f(a * b) == f(a) * f(b)
        @test f(a + b) == f(a) + f(b)
      end
    end
  end

  # abelian groups

  QG = group_algebra(QQ, abelian_group([2, 2]))
  @test QG isa GroupAlgebra
  @test QG !== group_algebra(QQ, abelian_group([2, 2]); cached = false)
  @test QG !== group_algebra(QQ, abelian_group([2, 2]); sparse = true)

  QG = group_algebra(QQ, abelian_group([2 for i in 1:10]); sparse = true)
  @test QG isa GroupAlgebra
  @test QG !== group_algebra(QQ, abelian_group([2 for i in 1:10]); sparse = true, cached = false)

  # test sparse arithmetic

  let
    G = SymmetricGroup(10)
    QG = group_algebra(QQ, G; sparse = true, cached = false)
    @test dim(QG) == factorial(10)
    #@test !is_commutative(QG) # needs https://github.com/Nemocas/AbstractAlgebra.jl/pull/1907
    @test sprint(show, MIME"text/plain"(), QG) isa String
    @test sprint(show, QG) isa String
    for i in 1:10
      a = rand(G)
      b = rand(G)
      c = a * b
      d = b * a
      aa = QG(a)
      bb = QG(b)
      cc = QG(c)
      dd = QG(d)
      @test aa * bb == cc
      @test bb * aa == dd
      @test (aa + bb)^2 == QG(a)^2 + cc + dd + QG(b)^2
      @test aa - bb == aa + (-bb)
      @test inv(aa) == QG(inv(a))
    end
  end

  let
    G = abelian_group([2, 3, 5000])
    QG = group_algebra(QQ, G; sparse = true, cached = false)
    @test dim(QG) == 2 * 3 * 5000
    @test is_commutative(QG)
    @test sprint(show, MIME"text/plain"(), QG) isa String
    @test sprint(show, QG) isa String
    for i in 1:10
      a = rand(G)
      b = rand(G)
      c = a + b
      d = b + a
      aa = QG(a)
      bb = QG(b)
      cc = QG(c)
      dd = QG(d)
      @test aa * bb == cc
      @test bb * aa == dd
      @test (aa + bb)^2 == QG(a)^2 + cc + dd + QG(b)^2
      @test aa - bb == aa + (-bb)
    end
  end

  let
    G = abelian_group([2, 3, 0])
    QG = group_algebra(QQ, G; sparse = true, cached = false)
    @test is_commutative(QG)
    @test sprint(show, MIME"text/plain"(), QG) isa String
    @test sprint(show, QG) isa String
  end

  let
    # 1892
    G = abelian_group([2, 3, 50])
    QG = group_algebra(QQ, G; sparse = true, cached = false)
    B = basis(QG)
    b = B[1]
    @test sprint(show, MIME"text/plain"(), b) isa String

    G = abelian_group([2, 3, 50])
    QG = group_algebra(QQ, G; sparse = false, cached = false)
    B = basis(QG)
    b = B[1]
    @test sprint(show, MIME"text/plain"(), b) isa String
  end

  let
    # Elements print as sums of c*e(g), so the identity e([0, 0]) of an
    # additive group differs from the zero element 0
    G = abelian_group([0, 0])
    g, h = gens(G)
    A = group_algebra(ZZ, G; sparse = true, cached = false)
    @test sprint(show, zero(A)) == "0"
    @test sprint(show, one(A)) == "e([0, 0])"
    @test sprint(show, 2*one(A)) == "2*e([0, 0])"
    @test sprint(show, A(g) + A(h)) == "e([1, 0]) + e([0, 1])"
    @test sprint(show, A(g + h)) == "e([1, 1])"
    @test sprint(show, 3*A(g) - A(-h); context = :compact => true) ==
      "3*e([1, 0]) - e([0, -1])"
    Ax, x = polynomial_ring(A, :x; cached = false)
    @test sprint(show, (A(g) + A(h))*x - A(g)) ==
      "(e([1, 0]) + e([0, 1]))*x - e([1, 0])"

    H = abelian_group([2, 2])
    a, b = gens(H)
    QH = group_algebra(QQ, H; sparse = false, cached = false)
    @test sprint(show, zero(QH)) == "0"
    @test sprint(show, one(QH)) == "e([0, 0])"
    @test sprint(show, QH(b)) == "e([0, 1])"
    y = -2*QH(a) + QQ(1, 2)*QH(a + b)
    @test sprint(show, y; context = :compact => true) ==
      "-2*e([1, 0]) + 1//2*e([1, 1])"
  end

  let
    # Elements of multiplicative groups print without e(...)
    S = SymmetricGroup(3)
    s, t = S([2, 1, 3]), S([2, 3, 1])
    for sparse in [false, true]
      A = group_algebra(QQ, S; sparse, cached = false)
      @test sprint(show, zero(A)) == "0"
      @test sprint(show, one(A)) == "()"
      @test sprint(show, 2*A(s) - A(t)) == "2*(1,2) - (1,2,3)"
      Ax, x = polynomial_ring(A, :x; cached = false)
      @test sprint(show, (A(s) + A(t))*x - A(s)) ==
        "((1,2) + (1,2,3))*x - (1,2)"
    end
  end

  # Sparse group algebras of infinite groups whose elements are mutable.
  @testset "Sparse, infinite group" begin
    G = abelian_group([0, 0, 0])
    g1, g2, g3 = gens(G)

    # Mutating a group element must not change stored elements.
    A = group_algebra(ZZ, G; sparse = true, cached = false)
    w = g1 + g2
    x = A(w)
    add!(w, g1)
    @test x == A(g1 + g2)
    @test x != A(2*g1 + g2)

    # Type stability
    x = A(g1)
    y = A(g2)
    @test @inferred(x + y) == @inferred(y + x)
    @test @inferred(x - y) == -@inferred(y - x)
    @test @inferred(x * y) == A(g1 + g2)
    @test @inferred((x + y)[g1]) == 1

    # Hashing
    @test hash(x + y) == hash(y + x)
    @test length(Set([x, y, A(g1), x * y, y * x])) == 3

    # Compact printing
    @test sprint(show, x; context = :compact => true) isa String
    @test sprint(show, Dict(x => 1)) isa String

    # In-place operations
    z = A(g3)
    @test add!(z, x, y) == A(g1) + A(g2)
    @test x == A(g1) && y == A(g2)
    @test add!(z, z, x) == 2*A(g1) + A(g2)
    @test addmul!(z, x, y) == 2*A(g1) + A(g2) + A(g1 + g2)
    @test mul!(z, x, ZZ(3)) == 3*A(g1)
    @test mul!(z, z, 2) == 6*A(g1)
    @test iszero(zero!(z))
    R = residue_ring(ZZ, 6)[1]
    B = group_algebra(R, G; sparse = true, cached = false)
    u = 2*B(g1) + 3*B(g2)
    @test mul!(u, u, R(3)) == 3*B(g2)

    # Products agree with the convolution of coefficient dictionaries
    d = Dict([i, j, i - j] => i - 2*j + 1 for i in -2:2 for j in -2:2)
    e = Dict([i, -i, j] => i*j - 1 for i in -3:3 for j in -1:1)
    de = Dict{Vector{Int}, Int}()
    for (u, c) in d, (v, k) in e
      de[u + v] = get(de, u + v, 0) + c*k
    end
    @test any(iszero, values(de))
    elem(d) = sum(c*A(G(u)) for (u, c) in d)
    @test elem(d) * elem(e) == elem(de)
    @test elem(e) * elem(d) == elem(de)
    v = elem(d)
    @test mul!(v, v, v) == elem(d) * elem(d)
    @test (2*B(g1) + B(g2)) * (3*B(g1) + B(g3)) ==
          2*B(g1 + g3) + 3*B(g1 + g2) + B(g2 + g3)

    # Coefficients, also of group elements not seen so far
    x = A(g1) + 2 * A(g2)
    @test @inferred(coeff(x, g2)) == 2
    @test coeff(x, g3) == 0

    # Support
    @test @inferred(support(x)) isa Vector{FinGenAbGroupElem}
    @test Set(support(x)) == Set([g1, g2])

    # Coefficients and support
    @test sum(c * A(g) for (c, g) in coefficients_and_support(x)) == x
    @test isempty(coefficients_and_support(zero(A)))

    # Augmentation is a ring homomorphism.
    y = A(g3) - 3 * A(g1 + g2)
    @test @inferred(augmentation(x)) == 3
    @test augmentation(x * y) == augmentation(x) * augmentation(y)
    @test iszero(augmentation(zero(A)))

    # Characteristic
    @test characteristic(A) == 0
    @test characteristic(B) == 6

    # Inverses
    @test inv(A(g1)) == A(-g1)
    @test inv(-A(g1 - g2)) == -A(g2 - g1)
    Q = group_algebra(QQ, G; sparse = true, cached = false)
    @test inv(2*Q(g1)) == Q(-g1) * QQ(1, 2)
    @test !is_invertible(2*A(g1))[1]
    @test !is_invertible(A(g1) + A(g2))[1]
    @test !is_invertible(zero(A))[1]
    @test_throws ErrorException inv(A(g1) + A(g2))

    # Denominator
    @test denominator(Q(g1) * QQ(1, 2) + Q(g2) * QQ(1, 3)) == 6
    @test denominator(zero(Q)) == 1
    @test denominator(A(g1)) == 1

    # Division by invertible elements
    x = A(g1) + 2 * A(g2)
    @test x / A(g3) == A(g1 - g3) + 2 * A(g2 - g3)
    @test (-A(g3)) \ x == -A(g1 - g3) - 2 * A(g2 - g3)
  end

  let
    # coefficient rings
    R = ZZ
    G = small_group(4, 2)
    RG = group_algebra(R, G)
    @test base_ring(RG) === ZZ
    @test is_one(one(RG))
  end
end
