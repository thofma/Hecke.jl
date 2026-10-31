@testset "Associative algebra lattice basics" begin
  @testset "PID" begin
    A = matrix_algebra(QQ, 2)
    b = basis(A)

    L = Hecke.lattice(A, ZZ, b[1:2])
    N = Hecke.embedded_module(ZZ, QQ, Hecke.coordinates(A, b[1:2]); overstructure = A)
    LN = Hecke.lattice(A, ZZ, N)
    @test algebra(L) === A
    @test base_ring(L) === ZZ
    @test Hecke.rank(L) == 2
    @test Hecke.ambient_rank(L) == dim(A)
    @test !Hecke.is_full_lattice(L)
    @test basis(L) == b[1:2]
    @test LN == L
    @test Hecke.underlying_module(LN) === N
    @test base_ring_type(typeof(L)) === ZZRing
    @test Hecke.algebra_type(typeof(L)) === typeof(A)
    @test Hecke.is_full_rank(L) == Hecke.is_full_lattice(L)

    B = basis_matrix(L)
    B[1, 1] = QQ(99)
    @test b[1] in L
    @test basis_matrix(L) == Hecke.coordinates(A, b[1:2])
    @test basis_matrix(L; copy = false) === basis_matrix(Hecke.underlying_module(L))
    PB = Hecke.pseudo_basis(L)
    @test Hecke.element.(PB) == basis(L)
    @test all(x -> Hecke.fractional_ideal(x) === nothing, PB)
    @test Hecke.is_full_rank(Hecke.lattice(A, ZZ, basis(A)))
    @test occursin("Lattice of rank 2", sprint(show, L))

    @test_throws ArgumentError Hecke.lattice(A, ZZ, identity_matrix(ZZ, dim(A)))
    @test_throws ArgumentError Hecke.lattice(A, ZZ, zero_matrix(QQ, 1, dim(A) - 1))
    @test_throws ArgumentError Hecke.lattice(A, ZZ, PB)

    A2 = matrix_algebra(QQ, 2)
    L2 = Hecke.lattice(A2, ZZ, basis(A2)[1:2])

    @test_throws ArgumentError Hecke.lattice(A, ZZ, basis(A2)[1:1])
    @test_throws ArgumentError Hecke.lattice(A, ZZ, Hecke.underlying_module(L2))

    wrong_rank = Hecke.embedded_module(ZZ, QQ, zero_matrix(QQ, 1, dim(A) - 1); overstructure = A)
    @test_throws ArgumentError Hecke.lattice(A, ZZ, wrong_rank)

    Z = Hecke.zero_lattice(A, ZZ)
    @test iszero(Z)
    @test Hecke.rank(Z) == 0
    @test Hecke.ambient_rank(Z) == dim(A)
    @test !Hecke.is_full_rank(Z)
    @test isempty(basis(Z))
    @test basis_matrix(Z) == zero_matrix(QQ, 0, dim(A))
    @test Hecke.lattice(A, ZZ, elem_type(A)[]) == Z
  end

  @testset "Degree localization" begin
    K, = rational_function_field(GF(13))
    R = localization(K, degree)
    A = group_algebra(K, small_group(2, 1))
    L = Hecke.lattice(A, R, basis(A))

    @test Hecke.is_full_lattice(L)
    @test basis_matrix(L) == identity_matrix(K, dim(A))

    P = K.fraction_field.base_ring
    LP = Hecke.lattice(A, P, basis(A))

    @test_throws ArgumentError Hecke.lattice(A, R, Hecke.underlying_module(LP))
  end

  @testset "Dedekind domain" begin
    K, = quadratic_field(5)
    O = maximal_order(K)
    A = group_algebra(K, small_group(2, 1))
    PM = pseudo_matrix(O, identity_matrix(K, dim(A)),
                       [fractional_ideal(O, one(O)) for _ in 1:dim(A)])
    L = Hecke.lattice(A, O, PM)
    LL = Hecke.lattice(A, O, PM; is_basis_matrix = true)
    LM = Hecke.lattice(A, O, identity_matrix(K, dim(A)))

    @test Hecke.rank(L) == dim(A)
    @test Hecke.is_full_lattice(L)
    @test LL == L
    @test LM == L

    @test matrix(basis_pmatrix(L)) == identity_matrix(K, dim(A))
    @test_throws ArgumentError basis_matrix(L)
    @test_throws ArgumentError coordinates(zero(L))
    @test length(Hecke.pseudo_basis(L)) == dim(A)
    @test_throws ArgumentError basis(L)

    I2 = fractional_ideal(O, O(2))
    I1 = fractional_ideal(O, one(O))
    PB = [Hecke._pseudo_element(basis(A)[1], I2), Hecke._pseudo_element(basis(A)[2], I1)]
    LPB = Hecke.lattice(A, O, PB)
    LPM = Hecke.lattice(A, O, pseudo_matrix(O, identity_matrix(K, dim(A)), [I2, I1]))
    @test LPB == LPM

    @test Hecke.lattice(A, O, Hecke.pseudo_basis(LPB)) == LPB

    @test basis_pmatrix(LPB; copy = false) ===
          basis_pmatrix(Hecke.underlying_module(LPB))
    copied = basis_pmatrix(LPB)
    matrix(copied)[1, 1] = K(99)
    Hecke.coefficient_ideals(copied)[1] = fractional_ideal(O, O(99))
    @test LPB == LPM

    @test_throws ArgumentError Hecke.lattice(A, ZZ, PM)
    @test_throws ArgumentError Hecke.lattice(A, O, pseudo_matrix(O, zero_matrix(K, 1, dim(A) + 1), [I1]))
    A2 = group_algebra(K, small_group(2, 1); cached = false)
    @test_throws ArgumentError Hecke.lattice(A, O, [Hecke._pseudo_element(basis(A2)[1], I1)])

    AQ = group_algebra(QQ, small_group(2, 1))
    @test_throws ArgumentError Hecke.lattice(AQ, O, PM)

    Z = Hecke.zero_lattice(A, O)
    @test iszero(Z)
  end

  @testset "Containment and equality" begin
    @testset "PID" begin
      A = matrix_algebra(QQ, 2)
      b = basis(A)

      L = Hecke.lattice(A, ZZ, b[1:2])

      @test b[1] in L
      @test !(b[3] in L)

      M = Hecke.lattice(A, ZZ, b[2:3])
      @test Hecke.is_compatible(L, M)

      @test hash(Hecke.lattice(A, ZZ, b[1:2])) == hash(L)

      A2 = matrix_algebra(QQ, 2)
      L2 = Hecke.lattice(A2, ZZ, basis(A2)[1:2])
      @test !Hecke.is_compatible(L, L2)

      @test_throws ArgumentError issubset(L, L2)
      @test L != L2

      @test_throws ArgumentError basis(A2)[1] in L

      Z = Hecke.zero_lattice(A, ZZ)

      @test issubset(Z, L)
    end

    @testset "PID hashing independent of the basis" begin
      F, t = rational_function_field(GF(7), "t")
      Rinf = localization(F, degree)
      for (R, K, u, a) in ((ZZ, QQ, ZZ(-1), QQ(1//2)),
                            (parent(numerator(t)), F, parent(numerator(t))(3), inv(t)),
                            (Rinf, F, Rinf(t/(t + 1)), t))
        A = matrix_algebra(K, 2)
        B = K[a 1 0 0; 0 3 1 0]
        C = K[K(u) 1; 0 1]*B
        L = Hecke.lattice(A, R, B; is_basis_matrix = true)
        N = Hecke.lattice(A, R, C; is_basis_matrix = true)
        M = Hecke.lattice(A, R, deepcopy(B))
        @test L == N == M
        @test (@inferred module_index(N, L)) == ideal(R, one(R))
        @test gen(module_index(N, L)) == one(R)
        @test (@inferred hash(L)) == hash(N) == hash(M)
        @test length(Set([L, N, M])) == 1
        @test Dict(L => 1)[N] == 1
        @test basis_matrix(L) == B
        @test basis_matrix(N) == C
      end
    end

    @testset "PID indices" begin
      F, t = rational_function_field(GF(7), "t")
      Rinf = localization(F, degree)
      for (R, K, s) in ((ZZ, QQ, ZZ(2)),
                        (parent(numerator(t)), F, numerator(t)),
                        (Rinf, F, Rinf(inv(t))))
        A = matrix_algebra(K, 2)
        B = basis(A)
        for r in (0, 2, dim(A))
          L = Hecke.lattice(A, R, B[1:r])
          N = s*L
          I = @inferred module_index(N, L)
          @test I == ideal(R, s^r)
          @test typeof(I) === ideal_type(typeof(R))
          @test module_index(N, L; check = false) == module_index(N, L)
          @test isone(module_index(L, L))
          @test base_ring(I) === R
          @test module_index(N, L) == module_index(Hecke.underlying_module(N),
                                                  Hecke.underlying_module(L))
        end
        L = Hecke.lattice(A, R, [K(1//2)*B[1], 3*B[2]])
        @test module_index(s*L, L) == ideal(R, s^2)
        @test module_index(s^2*L, L) == module_index(s^2*L, s*L)*module_index(s*L, L)
        @test_throws ArgumentError module_index(L, s*L)
        @test_throws ArgumentError module_index(Hecke.zero_lattice(A, R), L)
        @test_throws ArgumentError module_index(Hecke.lattice(A, R, B[3:4]), L)
        Aother = matrix_algebra(K, 2)
        @test_throws ArgumentError module_index(Hecke.lattice(Aother, R, basis(Aother)[1:2]), L)
      end
      A = matrix_algebra(F, 2)
      L = Hecke.lattice(A, parent(numerator(t)), basis(A))
      N = Hecke.lattice(A, Rinf, basis(A))
      @test_throws ArgumentError module_index(N, L)
    end

    @testset "Degree localization" begin
      K, = rational_function_field(GF(13))
      R = localization(K, degree)
      A = group_algebra(K, small_group(2, 1))
      L = Hecke.lattice(A, R, basis(A))

      @test all(x -> x in L, basis(A))

      P = K.fraction_field.base_ring
      LP = Hecke.lattice(A, P, basis(A))
      @test !Hecke.is_compatible(L, LP)
    end

    @testset "Dedekind domain" begin
      K, = quadratic_field(5)
      O = maximal_order(K)
      A = group_algebra(K, small_group(2, 1))
      PM = pseudo_matrix(O, identity_matrix(K, dim(A)),
                         [fractional_ideal(O, one(O)) for _ in 1:dim(A)])
      L = Hecke.lattice(A, O, PM)
      LL = Hecke.lattice(A, O, PM; is_basis_matrix = true)

      @test hash(LL) == hash(L)

      @test all(x -> x in L, basis(A))

      I2 = fractional_ideal(O, O(2))
      I1 = fractional_ideal(O, one(O))
      PB = [Hecke._pseudo_element(basis(A)[1], I2), Hecke._pseudo_element(basis(A)[2], I1)]
      LPB = Hecke.lattice(A, O, PB)

      @test !(basis(A)[1] in LPB)
      @test 2*basis(A)[1] in LPB
      @test basis(A)[2] in LPB
      @test PB[1] in LPB
      @test !(Hecke._pseudo_element(basis(A)[1], I1) in LPB)
      @test all(x -> x in LPB, Hecke.pseudo_basis(LPB))

      A2 = group_algebra(K, small_group(2, 1); cached = false)

      @test_throws ArgumentError Hecke._pseudo_element(basis(A2)[1], I1) in LPB

      M = 2*L

      @test issubset(M, L)
      @test !issubset(L, M)

      Z = Hecke.zero_lattice(A, O)

      @test issubset(Z, L)
    end
  end
end

# One lattice type handles scalar and order actions in both kinds of ambient.
@testset "Unified associative algebra lattices" begin
  F, t = rational_function_field(GF(7), "t")
  K, a = quadratic_field(-5)
  D = maximal_order(K)
  for (R, K) in ((ZZ, QQ), (parent(numerator(t)), F),
                 (localization(F, degree), F), (D, K))
    A = matrix_algebra(K, 2)
    O = Hecke.AssociativeAlgebraOrders.order(lattice(A, R, basis(A)))
    V = Hecke.Amodule(A, matrix.(basis(A)))
    for W in (A, V)
      C = lattice(W, R, identity_matrix(K, dim(W)))
      L = lattice(W, O, C)
      @test typeof(L) === Hecke.AssociativeAlgebraLattice{typeof(O), typeof(W)}
      @test base_ring(L) === O
      @test coefficient_ring(L) === R
      @test ambient_space(L) === W
      @test algebra(L) === A
      @test Hecke.base_field(L) === K
      @test Hecke.underlying_module(L) === Hecke.underlying_module(C)
      @test Hecke.coefficient_lattice(C) === C
      @test Hecke.coefficient_lattice(L) == C
      @test Hecke.coefficient_lattice(L) === Hecke.coefficient_lattice(L)
      @test rank(L) == dim(W)
      @test iszero(Hecke.zero_lattice(W, O))
      @test L != C
      @test_throws ArgumentError L + C
      @test L + L == intersect(L, L) == L
      @test Hecke.coefficient_lattice(2*L) == 2*C
      x = L(W isa Hecke.ModAlgAss ? W(fill(one(K), dim(W))) : one(A))
      @test parent(Hecke.elem_in_ambient(x)) === W
      @test Hecke.elem_in_ambient(x*O(one(A))) == Hecke.elem_in_ambient(x)
      @test x - x == zero(L)
      @test_throws ArgumentError O(one(A))*x
      @test parent(Hecke.elem_in_ambient(deepcopy(x))) === W
      if Hecke._ring_type(R) === Hecke._PID
        @test length(basis(L)) == rank(L)
      else
        @test_throws ArgumentError basis(L)
        @test length(Hecke.pseudo_basis(L)) == rank(L)
        @test all(b -> parent(Hecke.element(b)) === W, Hecke.pseudo_basis(L))
      end
    end
    e = A(K[1 0; 0 0])
    @test_throws ArgumentError lattice(A, O, [e])
    L = lattice(A, O, [e]; generate = true)
    @test rank(L) == 2
    @test Hecke.action(L, O(one(A))) == identity_matrix(K, 2)
    @test is_right_ideal(L) && !is_left_ideal(L)
    @test rank(lattice(A, O, [e]; side = :left, generate = true)) == 2
    @test rank(lattice(A, O, [e]; side = :twosided, generate = true)) == 4
    @test_throws ArgumentError lattice(V, O, identity_matrix(K, 2); side = :left)
    W = Hecke.Amodule(A, [zero_matrix(K, 0, 0) for _ in basis(A)])
    Z = lattice(W, O, zero_matrix(K, 0, 0))
    @test iszero(Z) && iszero(zero(Z))
    @test iszero(Hecke.elem_in_ambient(zero(Z)))
  end
end

# The existing module-lattice constructors coexist with the new lattice type.
@testset "Existing module lattices" begin
  A = matrix_algebra(QQ, 2)
  O = order(A, basis(A))
  M = Hecke.natural_lattice(O)
  V = M.V
  @test M isa Hecke.ModAlgAssLat
  @test !(M isa Hecke.AssociativeAlgebraLattice)
  @test M.base_ring === O
  @test lattice(V, O, identity_matrix(QQ, 2)) isa Hecke.ModAlgAssLat
  P = Hecke.AssociativeAlgebraOrder(O)
  L = lattice(V, P, identity_matrix(QQ, 2))
  @test L isa Hecke.AssociativeAlgebraLattice
  @test !(L isa Hecke.ModAlgAssLat)
  @test base_ring(L) === P
  @test Hecke.coefficient_lattice(L) == lattice(V, ZZ, identity_matrix(QQ, 2))
end

# Stability must include the ideals attached to an order's pseudo-basis.
@testset "Nonprincipal module lattice" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(R, ideal(R, 2, R(1 + a)))
  U = fractional_ideal(R, one(R))
  A = matrix_algebra(K, 2)
  es = [A(K[1 0; 0 0]), A(K[0 1; 0 0]),
        A(K[0 0; 1 0]), A(K[0 0; 0 1])]
  PO = pseudo_matrix(R, Hecke.coordinates(A, es), [U, I, inv(I), U])
  O = Hecke.AssociativeAlgebraOrders.order(lattice(A, R, PO))
  V = Hecke.Amodule(A, matrix.(basis(A)))
  P = pseudo_matrix(R, identity_matrix(K, 2), [U, I])
  L = lattice(V, O, P)
  @test coefficient_ring(L) === R
  @test lattice(V, O, P; generate = true) == L
  @test Hecke.action(L, O(one(A))) == identity_matrix(K, 2)
  @test_throws ArgumentError lattice(V, O, identity_matrix(K, 2))
  x = L(V(K.([1, 2])))
  @test Hecke.elem_in_ambient(x*O(2*es[2])) == V(K.([0, 2]))
  @test Hecke.underlying_module(L) isa Hecke.EmbeddedModule{Hecke._DD}
  @test_throws ArgumentError hom(L, L, identity_matrix(K, 2))
  M = Hecke.underlying_module(L)
  f = Hecke.AssociativeAlgebraLatticeMap(L, L,
        Hecke.EmbeddedModules._hom(M, M, identity_matrix(K, 2)))
  @test f(x) == x
  @test image(f) == L
  @test iszero(kernel(f))
  C = Hecke.coefficient_lattice(L)
  @test_throws ArgumentError hom(C, C, K[0 1; 0 0])
end
