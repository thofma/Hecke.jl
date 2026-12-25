function test_alg_morphism_char_0(A, B, AtoB)
  @test iszero(AtoB(zero(A)))
  @test iszero(AtoB\(zero(B)))
  @test isone(AtoB(one(A)))
  @test isone(AtoB\(one(B)))

  for i = 1:5
    c = rand(A, -10:10)
    d = rand(A, -10:10)
    @test AtoB\(AtoB(c)) == c
    @test AtoB\(AtoB(d)) == d
    @test AtoB(c + d) == AtoB(c) + AtoB(d)
    @test AtoB(c*d) == AtoB(c)*AtoB(d)

    e = rand(B, -10:10)
    f = rand(B, -10:10)
    @test AtoB(AtoB\(e)) == e
    @test AtoB(AtoB\(f)) == f
    @test AtoB\(e + f) == (AtoB\(e)) + (AtoB\(f))
    @test AtoB\(e*f) == (AtoB\(e)) * (AtoB\(f))
  end
end

function test_alg_morphism_char_p(A, B, AtoB)
  @test iszero(AtoB(zero(A)))
  @test iszero(AtoB\(zero(B)))
  @test isone(AtoB(one(A)))
  @test isone(AtoB\(one(B)))

  for i = 1:5
    c = rand(A)
    d = rand(A)
    @test AtoB\(AtoB(c)) == c
    @test AtoB\(AtoB(d)) == d
    @test AtoB(c + d) == AtoB(c) + AtoB(d)
    @test AtoB(c*d) == AtoB(c)*AtoB(d)

    e = rand(B)
    f = rand(B)
    @test AtoB(AtoB\(e)) == e
    @test AtoB(AtoB\(f)) == f
    @test AtoB\(e + f) == AtoB\(e) + AtoB\(f)
    @test AtoB\(e*f) == (AtoB\(e))*(AtoB\(f))
  end
end

# Native function-field models retain their field maps, including inseparability.
@testset "Function-field structure constant algebras" begin
  F, t = rational_function_field(GF(3), "t")
  _, x = polynomial_ring(F, "x")
  L, _ = function_field(x^3 - t)
  A, m = structure_constant_algebra(L)
  @test base_ring(A) === F
  @test dim(A) == degree(L)
  @test m(one(A)) == one(L)
  @test m(A[2]) == gen(L)
  for a in basis(A)
    @test preimage(m, m(a)) == a
  end
end

@testset "Associative algebras" begin

  # creation

  @test_throws ArgumentError structure_constant_algebra(QQ, map(QQ, reshape([1 2 1 2; 1 2 1 2], 2, 2, 2)))
  @test_throws ArgumentError structure_constant_algebra(QQ, reshape([2], 1, 1, 1); one = QQFieldElem[2, 3])

  A = structure_constant_algebra(QQ, reshape([1], 1, 1, 1); one = QQFieldElem[1])
  A = structure_constant_algebra(QQ, reshape([1], 1, 1, 1); one = Int[1])
  A = structure_constant_algebra(QQ, reshape([], 0, 0, 0); one = [])
  A = StructureConstantAlgebra(QQ, 0, QQFieldElem[])
  A = zero_algebra(StructureConstantAlgebra, QQ)
  fl, v = Hecke.find_one(A)
  @test fl && v == QQFieldElem[]

  A = @inferred associative_algebra(QQ, reshape([1, 0, 0, 2, 0, 1, 1, 0], (2, 2, 2)))
  @test dim(A) == 2
  @test base_ring(A) === QQ
  @test structure_constant_table(A) == reshape([1, 0, 0, 2, 0, 1, 1, 0], (2, 2, 2))
  @test structure_constant_table(A; copy = false) == reshape([1, 0, 0, 2, 0, 1, 1, 0], (2, 2, 2))

  K, = quadratic_field(2)
  A, m = structure_constant_algebra(K)
  @test base_ring(A) === QQ
  @test dim(A) == 2
  @test m(one(A)) == one(K)
  @test preimage(m, one(K)) == one(A)
  @test m(zero(A)) == zero(K)
  @test preimage(m, zero(K)) == zero(A)
  Kt, t = K["t"]
  L, b = number_field(t^2 + 3, "b")
  A, m = structure_constant_algebra(L)
  @test base_ring(A) === K
  @test dim(A) == 2
  @test m(one(A)) == one(L)
  @test preimage(m, one(L)) == one(A)
  @test m(zero(A)) == zero(L)
  @test preimage(m, zero(L)) == zero(A)

  @testset "Change of ring" begin

    # Restrict from number field to Q
    Qx, x = QQ["x"]
    f = x^3 - 2
    K, a = number_field(f, "a")

    A = StructureConstantAlgebra(matrix_ring(K, 2))
    B, BtoA = Hecke.restrict_scalars(A, QQ)
    @test base_ring(B) == QQ
    @test dim(B) == dim(A)*degree(K)

    test_alg_morphism_char_0(B, A, BtoA)

    # Extend to K again
    C, CtoB = Hecke._as_algebra_over_center(B)
    @test is_isomorphic(K, base_ring(C))
    @test dim(C) == dim(A)

    test_alg_morphism_char_0(C, B, CtoB)

    # Restrict from relative number field to Q
    Ky, y = K["y"]
    L, = number_field(y^2 - 3, "b")
    A = StructureConstantAlgebra(matrix_ring(L, 2))
    B, BtoA = Hecke.restrict_scalars(A, QQ)
    @test base_ring(B) == QQ
    @test dim(B) == dim(A)*absolute_degree(L)

    test_alg_morphism_char_0(B, A, BtoA)

    # Restrict from number field to number field
    g = x^9 - 15x^6 - 87x^3 - 125
    L, b = number_field(g, "b")
    KtoL = hom(K, L, -2//45*b^7 + 7//9*b^4 + 109//45*b)

    A = StructureConstantAlgebra(matrix_ring(L, 2))
    B, BtoA = Hecke.restrict_scalars(A, KtoL)

    @test base_ring(B) == K
    @test dim(B) == dim(A)*div(degree(L), degree(K))

    test_alg_morphism_char_0(B, A, BtoA)

    # Restrict from F_q to F_p
    Fp = GF(7)
    Fq, a = finite_field(7, 3, "a")

    A = StructureConstantAlgebra(matrix_ring(Fq, 2))
    B, BtoA = Hecke.restrict_scalars(A, Fp)
    @test base_ring(B) == Fp
    @test dim(B) == dim(A)*degree(K)

    test_alg_morphism_char_p(B, A, BtoA)

    # Extend to Fq again
    C, CtoB = Hecke._as_algebra_over_center(B)
    @test characteristic(base_ring(C)) == characteristic(Fq)
    @test degree(base_ring(C)) == degree(Fq)
    @test dim(C) == dim(A)

    test_alg_morphism_char_p(C, B, CtoB)

    # Extend from F_p^m to F_p^n
    Fqx, x = Fq["x"]
    f = x^2 + 5x + 2
    A = structure_constant_algebra(f)
    B, BtoA = Hecke._as_algebra_over_center(A)
    @test characteristic(base_ring(B)) == characteristic(Fq)
    @test absolute_degree(base_ring(B)) == degree(f)*degree(Fq)
    @test dim(B) == 1

    test_alg_morphism_char_p(B, A, BtoA)

    Fp = GF(3)
    mt = Array{elem_type(Fp), 3}(undef, 2, 2, 2)
    mt[1, 1, 1] = Fp(0)
    mt[1, 1, 2] = Fp(2)
    mt[1, 2, 1] = Fp(2)
    mt[1, 2, 2] = Fp(1)
    mt[2, 1, 1] = Fp(2)
    mt[2, 1, 2] = Fp(1)
    mt[2, 2, 1] = Fp(1)
    mt[2, 2, 2] = Fp(1)
    A = structure_constant_algebra(Fp, mt)
    B, BtoA = Hecke._as_algebra_over_center(A)
    @test characteristic(base_ring(B)) == characteristic(Fp)
    @test degree(base_ring(B)) == dim(A)
    @test dim(B) == 1

    test_alg_morphism_char_p(B, A, BtoA)

    # zero algebra

    A = structure_constant_algebra(QQ, Array{QQFieldElem}(undef, 0, 0, 0))
    @test dim(A) == 0
    A = structure_constant_algebra(QQ, Array{QQFieldElem}(undef, 0, 0, 0), QQFieldElem[])
    @test dim(A) == 0
  end

  # n = dim(A)^2 = dim(B)^2
  function test_mat_alg_morphism(AtoB::Hecke.AbsAlgAssMor, n::Int)
    A = domain(AtoB)
    B = codomain(AtoB)

    test_alg_morphism_char_p(A, B, AtoB)

    sum_of_diag = AtoB\B[1]
    for i = 2:n
      sum_of_diag += AtoB\B[(i - 1)*n + i]
    end
    @test isone(sum_of_diag)

    # B[i + (j - 1)*n]*B[k + (l - 1)*n] == B[i + (l - 1)*n], if j == k, and 0, otherwise
    for j = 1:n
      jN = (j - 1)*n
      for i = 1:n
        ji = jN + i
        for l = 1:n
          lN = (l - 1)*n
          for k = 1:n
            if j == k
              @test AtoB\(B[ji]*B[k + lN]) == AtoB\B[i + lN]
            else
              @test iszero(AtoB\(B[ji]*B[k + lN]))
            end
          end
        end
      end
    end
  end

  @testset "Matrix Algebra" begin
    Fp = GF(7)
    Fq, a = finite_field(7, 2, "a")

    A = StructureConstantAlgebra(matrix_ring(Fq, 3))
    B, AtoB = Hecke._as_matrix_algebra(A)
    @test dim(B) == dim(A)

    test_mat_alg_morphism(AtoB, 3)

    G = SymmetricGroup(4)
    A = StructureConstantAlgebra(GroupAlgebra(Fp, G))[1]
    Adec = Hecke.decompose(A)

    i = 2
    B = Adec[1][1]
    while dim(B) != 9
      B = Adec[i][1]
      i += 1
    end

    C, BtoC = Hecke._as_matrix_algebra(B)

    test_mat_alg_morphism(BtoC, 3)

    i = 2
    B = Adec[1][1]
    while dim(B) != 4
      B = Adec[i][1]
      i += 1
    end

    C, BtoC = Hecke._as_matrix_algebra(B)

    test_mat_alg_morphism(BtoC, 2)
  end

  @testset "Primitive idempotents over number fields" begin
    H = quaternion_algebra(QQ, -1, -1)
    B = matrix_algebra(QQ, H, 2)

    # This change of basis forces the search to try combinations.
    z = matrix(H, 2, 2, [zero(H), one(H), H[2], one(H)])
    C = matrix_algebra(QQ, H, [matrix(3*x) + z for x in basis(B)]; is_basis = true)
    @test all(x -> is_irreducible(minpoly(x)), basis(C))

    D = quaternion_algebra(QQ, -1, -3)
    K, _ = quadratic_field(5)
    H_K = quaternion_algebra(K, -one(K), -one(K))
    cases = (("Reported basis", B), ("Changed basis", C),
             ("Other quaternion component", matrix_algebra(QQ, D, 2)),
             ("Split component", matrix_algebra(QQ, 2)),
             ("Quadratic center", matrix_algebra(K, H_K, 2)))
    @testset "$name" for (name, M) in cases
      A = structure_constant_algebra(base_ring(M), multiplication_table(M);
                                     check = false)
      idempotents = Hecke._primitive_idempotents(A)
      @test length(idempotents) == 2
      e, f = idempotents
      # Any nontrivial idempotent in M_2(D) is primitive.
      @test is_idempotent(e) && !iszero(e) && !isone(e)
      @test f == one(A) - e
    end

    @testset "Division algebra" begin
      S, _ = Hecke.StructureConstantAlgebra(H)
      @test Hecke._primitive_idempotents(S) == [one(S)]
      @test_throws "No nontrivial idempotent found in the basis search" begin
        Hecke._find_non_trivial_idempotent_from_basis(S)
      end
    end
  end

  # Include quotient representatives that need correction or are not orthogonal.
  @testset "Primitive idempotents with Jacobson radical" begin
    _, x = polynomial_ring(QQ, "x")
    A = structure_constant_algebra(x^2*(x - 1)^2)

    e12 = QQ[0 1 0; 0 0 0; 0 0 0]
    e13 = QQ[0 0 1; 0 0 0; 0 0 0]
    e23 = QQ[0 0 0; 0 0 1; 0 0 0]
    T = matrix_algebra(QQ, [QQ[1 1 0; 0 0 0; 0 0 0],
                            QQ[0 0 0; 0 1 1; 0 0 0],
                            QQ[0 0 1; 0 0 0; 0 0 1],
                            e12, e13, e23]; is_basis = true)
    B, _ = StructureConstantAlgebra(T)

    K = GF(2)
    _, t = polynomial_ring(K, "t")
    D = structure_constant_algebra((t^2 + t + 1)^2)
    C, _ = StructureConstantAlgebra(matrix_algebra(K, D, 2))
    @test Hecke._primitive_idempotents(D) == [one(D)]
    @test isempty(Hecke._primitive_idempotents(zero_algebra(K)))

    cases = (("Polynomial quotient", A, 2), ("Triangular", B, 3),
             ("Matrix quotient over a larger center", C, 2))
    @testset "$name" for (name, S, n) in cases
      idempotents = Hecke._primitive_idempotents(S)
      @test length(idempotents) == n
      @test all(e -> !iszero(e) && is_idempotent(e), idempotents)
      @test all(iszero(e*f) for e in idempotents for f in idempotents if e != f)
      @test sum(idempotents) == one(S)
    end
  end

  @testset "Splitting at infinite place" begin
    G = small_group(8, 4)
    Qx, x = polynomial_ring(QQ, "x")
    K, a = number_field(x - 1, "a")
    A = Hecke.GroupAlgebra(K, G)
    H = first(c[1] for c in Hecke.decompose(A) if dim(c[1]) == 4)
    P = infinite_places(K)[1]
    @test !is_split(H, P)

    K, a = number_field(x - 1, "a")
    A = Hecke.GroupAlgebra(K, G)
    H = first(c[1] for c in Hecke.decompose(A) if dim(c[1]) == 1)
    P = infinite_places(K)[1]
    @test is_split(H, P)

    K, a = number_field(x^2 - 2, "a")
    HH = Hecke.quaternion_algebra2(2, 3)
    A = structure_constant_algebra(K, map(K, HH.mult_table))
    Ps = real_places(K)
    @test is_split(A, Ps[1])
    @test is_split(A, Ps[2])
  end

  A = zero_algebra(QQ)
  @test_throws ArgumentError direct_product(typeof(A)[])
end
