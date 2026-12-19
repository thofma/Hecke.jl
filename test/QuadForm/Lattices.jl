@testset "Lattices" begin
  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x^2-2
  K, a = number_field(f,"a")
  D = matrix(K, 3, 3, [1//64, 0, 0, 0, 1//64, 0, 0, 0, 1//64])
  gensL = [[32, 0, 0], [944*a+704, 0, 0], [16, 16, 0], [72*a+96, 72*a+96, 0], [4*a, 4*a+8, 8], [20*a+32, 52*a+72, 32*a+40]]
  L = @inferred quadratic_lattice(K, gensL, gram = D)
  D = matrix(K, 3, 3, [1//64, 0, 0, 0, 1//64, 0, 0, 0, 1//64])
  gensM = [[32, 0, 0], [720*a+448, 0, 0], [16, 16, 0], [152*a+208, 152*a+208, 0], [4*a+24, 4*a, 8], [116*a+152, 20*a+32, 32*a+40]]
  M = @inferred quadratic_lattice(K, gensM, gram = D)
  @test norm(volume(M))*discriminant(K)^rank(L) == abs(det(restrict_scalars(M, QQ)))

  p = prime_decomposition(base_ring(L), 2)[1][1]
  @test @inferred is_locally_isometric(L, M, p)
  @test @inferred Hecke.is_locally_isometric_kirschmer(L, M, p)
  @test is_rationally_isometric(L, M)
  @test is_rationally_isometric(L, M, real_places(K)[1])

  q = quadratic_space(K, diagonal_matrix(Hecke.diagonal_of_rational_span(L)))
  @test is_isometric(ambient_space(L),q)
  gensL = gens(L, minimal=true)
  L1 = lattice(ambient_space(L), matrix(gensL))
  @test L1 == L

  L = quadratic_lattice(K, gensM, gram = 9*8*identity_matrix(K,3))
  p = prime_decomposition(base_ring(L), 2)[1][1]
  fl = false
  while !fl && is_integral(norm(L)) #for safety
    fl, Lover = Hecke.is_maximal_integral(L)
    @test ambient_space(Lover) === ambient_space(L)
    L = Lover
  end

  @test Hecke.is_maximal_integral(L, p)[1]
  @test !is_modular(L)[1]
  OK = maximal_order(K)
  p3 = prime_ideals_over(OK, 3)[1]
  @test is_modular(L, p3)[1]
  @test norm(volume(L))*discriminant(OK)^rank(L) == abs(det(restrict_scalars(L, QQ)))

  @test ambient_space(dual(L)) === ambient_space(L)
  @test ambient_space(Hecke.lattice_in_same_ambient_space(L,pseudo_matrix(L))) === ambient_space(L)


  B = identity_matrix(K, 3)
  Bp = pseudo_matrix(B)
  # test lazy creation of the ambient space.
  L = quadratic_lattice(K,Bp, gram=D)
  @test dim(ambient_space(L)) == 3
  @test degree(L) == ncols(L.pmat.matrix)
  @test sprint(show, L) isa String
  @test gram_matrix(ambient_space(L)) == D

  L = quadratic_lattice(K,B, gram=D)
  @test dim(ambient_space(L)) == 3
  @test sprint(show, L) isa String
  @test gram_matrix(ambient_space(L)) == D


  # printing
  @test sprint(show, L) isa String

  # Smoke test for genus symbol
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 2, "a")
  L = @inferred quadratic_lattice(K, identity_matrix(K, 10), gram = 35*identity_matrix(K, 10))
  P = prime_decomposition(maximal_order(K), 5)[1][1]
  #GM = @inferred Hecke._genus_symbol_kirschmer(L, P)
  #@test GM._genus_symbol_kirschmer(L, P).data == [(10, 1, 1)]

  #P = prime_decomposition(maximal_order(K), 2)[1][1]
  #GS = @inferred Hecke._genus_symbol_kirschmer(L, P)
  #@test GS.data[1] == [10]
  #@test GS.data[2] == [0]
  #@test GS.data[3] == [2]
  #@test GS.data[4] == [35]
  #@test GS.data[5] == []

  Qx, x = QQ["x"];
  K, a = number_field(x^2 - 2, cached = true);
  Kt, t = K["t"];
  L, b = number_field(t^2 + 11, "b", check = true)
  p = prime_decomposition(maximal_order(K), 2)[1][1]
  P = prime_decomposition(maximal_order(L), p)[1][1]
  H = @inferred Hecke.lattice(quadratic_space(K, 2 * identity_matrix(K, 3)), pseudo_matrix(identity_matrix(K, 3), [p, p, p]))
  #@test Hecke._genus_symbol_kirschmer(H, ZZRingElem(2)) == Any[(3, 4, true, 4, -64)]
  @test @inferred is_locally_isometric(H, H, p)

  H = Hecke.lattice(hermitian_space(L, L(elem_in_nf(uniformizer(p))) * identity_matrix(L, 3)), pseudo_matrix(identity_matrix(L, 3), [P, P, P]))
  #@test Hecke._genus_symbol_kirschmer(H, p) == Any[(3, 3, false)]
  @test @inferred is_locally_isometric(H, H, p)
  GH = @inferred genus(H, p)
  GH2 = @inferred genus(HermLat, L, p, [(3, 3, -1)])
  @test GH == GH2

  V = @inferred hermitian_space(L, L(a) * identity_matrix(L, 3))
  M = @inferred Hecke.maximal_integral_lattice(V)
  GM = @inferred genus(M, p)
  GM2 = @inferred genus(HermLat, L, p, [(0, 2, 1), (1, 1, -1)])
  @test GM == GM2
  q = prime_decomposition(maximal_order(K), 11)[1][1]
  @test Hecke.genus(M, q) == genus(HermLat, L, q, [(-1, 2, 1), (0, 1, 1)])

  L, _ = number_field(t^2 - gen(K) * t + 1)
  V = hermitian_space(L, L(a) * identity_matrix(L, 3))
  M = @inferred Hecke.maximal_integral_lattice(V)
  @test Hecke.genus(M, p) == genus(HermLat, L, p, [(-2, 2, 1, 0), (0, 1, -1, 0)])

  V = hermitian_space(L, L(10) * identity_matrix(L, 3))
  M = @inferred Hecke.maximal_integral_lattice(V)
  @test Hecke.genus(M, p) == genus(HermLat, L, p, [(-2, 2, 1, 0), (0, 1, 1, 0)])

  K, a = cyclotomic_real_subfield(8, "a")
  Kt, t = K["t"]
  E, b = number_field(t^2 - a * t + 1, "b")
  p = prime_decomposition(maximal_order(K), 2)[1][1]
  P = prime_decomposition(maximal_order(E), p)[1][1]
  ME = maximal_order(E)
  pm = pseudo_matrix(matrix(E, 3, 3, [1, 0, 0, b, 1, 0, 0, 0, 1]), [one(E)*ME, inv(P)^2, one(E)*ME])
  V = @inferred hermitian_space(E, identity_matrix(E, 3))
  L = @inferred lattice(V, pm)
  o = @inferred Hecke.automorphism_group_order(L)
  @test o == 1536

  @test ambient_space(P*L) === ambient_space(L)

  @test is_sublattice(L, P*L)
  @test !is_sublattice(P * L, L)
  @test issubset(P*L, L)
  @test !issubset(L, P*L)
  @test is_integral(L) == is_sublattice(dual(L), L)
  VV = hermitian_space(E, identity_matrix(E, 3), cached = false)
  LL = lattice(VV, pm)
  @test L != LL
  @test !issubset(L, LL)

  K, a = rationals_as_number_field()
  OK = maximal_order(K)
  q = quadratic_space(K, K[1 0; 0 1])
  L = fractional_ideal(OK, K(1//2))*lattice(q)
  S = lattice(q, matrix(gens(L)[1:1]))
  LS =  @inferred intersect(L, S)
  @test is_sublattice(L, LS) && is_sublattice(S, LS)
  T = @inferred orthogonal_submodule(L, S)
  @test is_sublattice(L, T)

  E8 = root_lattice(:E,8)
  L = Hecke._to_number_field_lattice(E8)
  @test L == dual(L)

  K, a = cyclotomic_real_subfield(8, "a")
  Kt, t = K["t"]
  E, b = number_field(t^2 - a * t + 1, "b")
  V = hermitian_space(E, gram_matrix(root_lattice(:E, 8)))
  L = lattice(V)
  @test L == dual(L)
  R = @inferred fixed_ring(L)
  @test R === base_ring(base_ring(L))
  @test is_maximal(R)

  L = root_lattice(:E, 8)
  R = @inferred fixed_ring(L)
  @test R == ZZ
  @test R == base_ring(L)

  # Use ZZRingElem in the automorphism group computation (issue 1054)
  Qx, x = QQ["x"]
  K, a = number_field(x^2 + 1, "a")
  OK = maximal_order(K)
  G = pseudo_matrix(matrix(K, 6, 6 ,[876708188094148315826780735392810, 798141405233250328867679564294410, -352823337641433300965521329447720, 326768950610851461363580717982402, -690595881941554449465975342845028, 433433545243019702766746394677218, 798141405233250328867679564294410, 867615301468758683549323652197099, -301315621373858240463110267500961, 316796431934778296047626373086339, -725765288914917260527454069649226, 505082964151083450666500945258490, -352823337641433300965521329447720, -301315621373858240463110267500961, 809946152369211852531731702980788, -343784636213856787915462553587466, 84764902049682607076640678540130, -613908853150167850995565570653796, 326768950610851461363580717982402, 316796431934778296047626373086339, -343784636213856787915462553587466, 219957919673551825679009958633894, -226934633316066727073394927118195, 298257387132139131540277459301842, -690595881941554449465975342845028, -725765288914917260527454069649226, 84764902049682607076640678540130, -226934633316066727073394927118195, 671443408734467545153681225010914, -277626128761200144008657217470664, 433433545243019702766746394677218, 505082964151083450666500945258490, -613908853150167850995565570653796, 298257387132139131540277459301842, -277626128761200144008657217470664, 640432299215298238271419741190578]), [ one(K)*OK, one(K)*OK, one(K)*OK, one(K)*OK, one(K)*OK, one(K)*OK ])
  L = lattice(hermitian_space(K, identity_matrix(K, 6)), G)
  @test automorphism_group_order(L) == 4
  @test is_isometric_with_isometry(L, L)[1]
end

@testset "Rank-zero automorphisms and isometries" begin
  # Rank-zero quadratic and hermitian lattices have trivial automorphisms.
  _, x = polynomial_ring(QQ, "x")
  K, _ = number_field(x^2 - 2, "a")
  _, t = polynomial_ring(K, "t")
  E, _ = number_field(t^2 + 1, "b")
  for (F, constructor) in ((K, quadratic_lattice), (E, hermitian_lattice))
    Z = constructor(F, []; gram = identity_matrix(F, 2))
    @test automorphism_group_order(Z) == 1
    @test automorphism_group_generators(Z; ambient_representation = true) ==
          [identity_matrix(F, 2)]
    @test automorphism_group_generators(Z; ambient_representation = false) ==
          [identity_matrix(F, 0)]
    @test is_isometric(Z, Z)
    @test is_isometric_with_isometry(Z, Z) == (true, zero_matrix(F, 0, 0))
    N = constructor(F; gram = diagonal_matrix(F, [1, -1]))
    for (L, M) in ((Z, N), (N, Z))
      @test !is_isometric(L, M)
      @test is_isometric_with_isometry(L, M) == (false, zero_matrix(F, 0, 0))
    end
  end

  Z = quadratic_lattice(E, []; gram = identity_matrix(E, 2))
  @test is_isometric(Z, Z)
end

@testset "Definite number field lattice isometry" begin
  # Check sign compatibility and isometry certificates for both lattice types.
  _, x = polynomial_ring(QQ, "x")
  K, _ = number_field(x^2 - 2, "a")
  E, _ = number_field(x^2 + 1, "b")
  for (F, make_lattice) in ((K, quadratic_lattice), (E, hermitian_lattice))
    for n in 1:2
      D = identity_matrix(F, n)
      P = make_lattice(F; gram = D)
      N = make_lattice(F; gram = -D)
      for (L, M) in ((P, N), (N, P))
        @test !is_isometric(L, M)
        @test is_isometric_with_isometry(L, M) ==
              (false, zero_matrix(F, 0, 0))
      end

      U = identity_matrix(F, n)
      U[1, n] = 1
      for (s, L) in ((1, P), (-1, N))
        M = make_lattice(F, U; gram = s * D)
        for (A, B) in ((L, L), (L, M), (M, L))
          @test is_isometric(A, B)
          fl, T = is_isometric_with_isometry(A, B)
          @test fl
          @test base_ring(T) === F
          @test T * gram_matrix(rational_span(B)) *
                map_entries(involution(A), transpose(T)) ==
                gram_matrix(rational_span(A))
        end
        M = make_lattice(F; gram = 2 * s * D)
        @test !is_isometric(L, M)
        @test is_isometric_with_isometry(L, M) ==
              (false, zero_matrix(F, 0, 0))
      end
    end

    I = make_lattice(F; gram = diagonal_matrix(F, [1, -1]))
    for s in (1, -1)
      L = make_lattice(F; gram = s * identity_matrix(F, 2))
      @test !is_isometric(L, I)
      @test is_isometric_with_isometry(L, I) ==
            (false, zero_matrix(F, 0, 0))
      @test is_isometric_with_isometry(I, L) ==
            (false, zero_matrix(F, 0, 0))
    end
    @test_throws ArgumentError is_isometric_with_isometry(I, I)
  end
end

@testset "Misc" begin
  Qx, x = QQ["x"]
  K, a = number_field(x - 1, "a")
  Kt, t = K["t"]
  E, b = number_field(t^2 - 2, "b")
  p = prime_decomposition(maximal_order(K), 2)[1][1]
  u = @inferred Hecke._non_norm_rep(E, K, p)
  @test parent(u) === K
  @test @inferred !is_local_norm(E, u, p)
  @test valuation(u - 1, p) ==  normic_defect(E, u, p)
end

@testset "Jordan decomposition" begin
  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x - 1;
  K, a = number_field(f)
  D = matrix(K, 3, 3, [3, 2, 1, 2, 3, 1, 1, 1, 1]);
  gs = [[1, -1, 0], [1, -1, 0], [0, 1, -1], [0, 1, -1]]
  L = quadratic_lattice(K, gs, gram = D)
  p = prime_decomposition(maximal_order(K), 2)[1][1]
  B, B, S = jordan_decomposition(L, p)
  @test length(S) == 1
end

@testset "Restricton of scalars" begin
  E, b = cyclotomic_field_as_cm_extension(7, cached = false)
  V = hermitian_space(E, 4)
  L = lattice(V)
  Vres, VrestoV = restrict_scalars(ambient_space(L), QQ)
  @test domain(VrestoV) === Vres
  @test codomain(VrestoV) === ambient_space(L)
  Lres = restrict_scalars(L, QQ)
  @test ambient_space(Lres) === Vres
  @test all(v -> VrestoV(VrestoV\v) == v, gens(L))

  # restriction of scalars from QQ to QQ rescales the form by alpha
  V = quadratic_space(QQ, QQ[2 1; 1 2])
  Vres, VrestoV = restrict_scalars(V, QQ)
  @test gram_matrix(Vres) == gram_matrix(V)
  @test codomain(VrestoV) === V
  Vres, = restrict_scalars(V, QQ, QQ(3))
  @test gram_matrix(Vres) == 3 * gram_matrix(V)

  # restriction of scalars of a ZZ-lattice to QQ keeps its basis
  L = lattice(V, QQ[1 1; 1//2 0])
  Lres = restrict_scalars(L, QQ)
  @test basis_matrix(Lres) == basis_matrix(L)
  @test gram_matrix(Lres) == gram_matrix(L)
  Lres, VrestoV = restrict_scalars_with_map(L, QQ, QQ(3))
  @test gram_matrix(Lres) == 3 * gram_matrix(L)
  @test restrict_scalars(L, VrestoV) == Lres
  L = integer_lattice(gram = ZZ[2 1; 1 2])
  @test gram_matrix(restrict_scalars(L, QQ)) == gram_matrix(L)

  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 2
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
  gs = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-2*b - 2, b + 6, 0]), map(E, [0, 1, 1]), map(E, [b - 6, -6*b + 6, 0])]
  gs2 = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-2*b - 2, b + 6, 0]), map(E, [0, 1, 1])]
  L = hermitian_lattice(E, gs, gram = D)
  M = hermitian_lattice(E, gs2, gram = D)

  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 1
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
  gs = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-1, -4*b + 6, 0]), map(E, [16*b - 2, -134*b - 71, -2*b - 1]), map(E, [3*b - 92, -1041//2*b + 1387//2, -15//2*b + 21//2])]
  O = hermitian_lattice(E, gs, gram = D)

  Lres, f = Hecke.restrict_scalars_with_map(L, QQ)
  Mres = Hecke.restrict_scalars(M, f)
  @test Lres == Hecke.restrict_scalars(L, f)
  @test is_sublattice(Lres, Mres)
  @test_throws ArgumentError Hecke.restrict_scalars(O, f)
end

@testset "#859" begin
  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 1
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
  gs = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [b + 2, 1, 0])]
  L = hermitian_lattice(E, gs, gram = D)
  pm = pseudo_hnf(pseudo_matrix(L))
  LL = lattice(ambient_space(L), pm)
  @test L == LL
end

@testset "Intersection/primitive closure restrict scalars" begin
  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 1
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
  gs = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6, -10*b + 10, 0]), map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [-46*b + 71, 363//2*b + 145//2, -21//2*b + 49//2])]
  gs2 = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6, -10*b + 10, 0]), map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [1 + a + b, 1, 0])]
  gs3 = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [2 + 2*a + 2*b, 2, 0])]
  L1 = hermitian_lattice(E, gs, gram = D)
  L2 = hermitian_lattice(E, gs2, gram = D)
  L3 = hermitian_lattice(E, gs3, gram = D)
  L4 = hermitian_lattice(E, gs, gram = 2*D)

  L13 = @inferred intersect(L1, L3) #non full rank case
  @test is_sublattice(L1, L13) && is_sublattice(L3, L13)
  @test intersect(L1, L2) == Hecke._intersect_via_restriction_of_scalars(L1, L2) #full rank case
  @test_throws ArgumentError intersect(L1, L4)

  L13clos1 = @inferred primitive_closure(L1, L13)
  L13clos3 = @inferred saturate(L3, L13)
  @test L13clos1 == L13
  @test L13clos3 != L13 && is_sublattice(L13clos3, L13)
  @test intersect(L13clos1, L13clos3) == L13

  L13orth = @inferred orthogonal_submodule(L1, L13)
  @test rank(intersect(L13clos1, L13orth)) == 0
end

@testset "Direct sums" begin
  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 1
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
  gs = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6, -10*b + 10, 0]), map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [-46*b + 71, 363//2*b + 145//2, -21//2*b + 49//2])]
  gs2 = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6, -10*b + 10, 0]), map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [1 + a + b, 1, 0])]
  gs3 = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [2 + 2*a + 2*b, 2, 0])]
  L1 = hermitian_lattice(E, gs, gram = D)
  L2 = hermitian_lattice(E, gs2, gram = D)
  L3 = hermitian_lattice(E, gs3, gram = D)
  L4 = hermitian_lattice(E, gs, gram = 2*D)
  @test genus(direct_sum(L1, L2)[1]) == direct_sum(genus(L1), genus(L2))
  @test genus(direct_product(L3, L4)[1]) == direct_sum(genus(L3), genus(L4))
  L5, inj, proj = @inferred biproduct(L1, L2, L3, L4)
  for i in 1:4, j in 1:4
    f = compose(inj[i], proj[j])
    m = f.matrix
    @test i == j ? isone(m) : iszero(m)
  end
end

@testset "Trace equivalence" begin
  E8 = rescale(root_lattice(:E,8),-6)
  f = matrix(QQ, 8, 8, [ 1  0  0  0  0  0  0  0;
                         0  1  0  0  0  0  0  0;
                         1  2  4  4  3  2  1  2;
                        -2 -4 -6 -5 -4 -3 -2 -3;
                         2  4  6  4  3  2  1  3;
                        -1 -2 -3 -2 -1  0  0 -2;
                         0  0  0  0  0 -1  0  0;
                        -1 -2 -3 -3 -2 -1  0 -1])

  g = matrix(QQ, 8, 8, [-1 -1  0  0  0  0  0  0;
                         1  0  0  0  0  0  0  0;
                         0  1  1  0  0  0  0  0;
                         0  0  0  1  0  0  0  0;
                         0  0  0  0  1  0  0  0;
                         0  0  0  0  0  1  1  0;
                        -2 -4 -6 -5 -4 -3 -2 -3;
                        0  0  0  0 0  0  0  1])

  for h in [f, g]
    n = multiplicative_order(h)
    M = kernel_lattice(E8, cyclotomic_polynomial(n)(h))
    hM = Hecke.solve(basis_matrix(M), basis_matrix(M)*h; side = :left)
    @test is_cyclotomic_polynomial(minpoly(hM))
    M = integer_lattice(gram = gram_matrix(M))
    H, res = hermitian_structure_with_transfer_data(M, hM)
    @test rank(H) == divexact(rank(M), euler_phi(n))
    @test domain(res) === ambient_space(M)
    @test codomain(res) === ambient_space(H)
    M2, h2 = trace_lattice_with_isometry(H, res)
    @test M2 == M
    @test h2 == hM
    H2 = hermitian_structure(M2, h2, res = res)
    @test H2 == H
    M2, h2, res2 = trace_lattice_with_isometry_and_transfer_data(H)
    mb = block_diagonal_matrix([absolute_representation_matrix(gen(base_field(H))) for j in 1:rank(H)])
    @test h2 == mb
    @test genus(M2) == genus(M)
    E = base_field(H)
    OE = maximal_order(E)
    DKQ = different(base_ring(OE))*OE
    DEK = different(OE)
    DEQ = DEK*DKQ
    @test is_integral(DEQ*scale(H))                     # M is integral
    @test is_integral(different(base_ring(OE))*norm(H)) # M is even
    H2 = inv(DEQ)*dual(H)
    Mv, h2 = trace_lattice_with_isometry(H2, res)
    @test h2 == hM
    @test Mv == dual(M)
  end

  L, f = trace_lattice_with_isometry(E8)
  @test isone(-f)
  L, f = trace_lattice_with_isometry(E8, order = 1)
  @test isone(f)
  @test_throws ArgumentError trace_lattice_with_isometry(E8, order = 3)
end

@testset "Fix #1210: trace equivalence for infinite isometries" begin
  L = integer_lattice(; gram=QQ[1 2; 2 1])
  f = QQ[4 -1; 1 0]
  H, res = @inferred hermitian_structure_with_transfer_data(L, f)
  @test trace_lattice_with_isometry(H, res) == (L, f)
end

@testset "Hashes" begin
  E, b = cyclotomic_field_as_cm_extension(14)
  V = hermitian_space(E, 2)
  L = lattice(rescale(V, b+inv(b)))
  @test length(unique!([L, intersect(L, L)])) == 1
end

@testset "Minimal generators" begin
  # minimal generators span the lattice, also for non-free lattices and
  # lattices which are not of full rank
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 + 5, "a")
  OK = maximal_order(K)
  V = quadratic_space(K, 3)
  P = fractional_ideal(OK, prime_decomposition(OK, 2)[1][1])
  O = fractional_ideal(OK, 1 * OK)
  @test !is_principal(P)
  for pm in [pseudo_matrix(K[1 0 0; 0 1 1], [O, P]),
             pseudo_matrix(K[1 0 0; 0 1 1; 0 0 1], [O, O, P]),
             pseudo_matrix(K[1 0 0; 0 1 1; 0 0 1], [O, O, P^2]),
             pseudo_matrix(K[1 0 0; 0 1 1; 0 0 1], [P, O, P]),
             pseudo_matrix(K[1 0 2], [P]),
             pseudo_matrix(K[0 1 0; 0 0 1], [P, O]),
             pseudo_matrix(K[0 1 0; 0 0 1], [P, P]),
             pseudo_matrix(K[0 1 1], [P])]
    L = lattice(V, pm)
    g = gens(L; minimal = true)
    @test all(v -> length(v) == 3, g)
    @test lattice(V, g) == L
    fl = is_principal(prod(coefficient_ideals(pm)))
    @test length(g) == (fl ? rank(L) : rank(L) + 1)
    @test gens(L; minimal = true) === g
    @test lattice(V, gens(L)) == L
  end
  @test isempty(gens(lattice(V, []); minimal = true))

  E, b = cyclotomic_field_as_cm_extension(7)
  H = lattice(hermitian_space(E, 2))
  g = gens(H; minimal = true)
  @test lattice(ambient_space(H), g) == H
  @test length(g) < length(gens(H))
end

@testset "Definiteness, scaling and modularity" begin
  # can_scale_totally_positive, scalar multiples, rescaling, is_modular
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  OK = maximal_order(K)
  V = quadratic_space(K, K[1 0; 0 a + 3])
  L = lattice(V)
  @test is_positive_definite(L) && !is_negative_definite(L)
  @test is_negative_definite(rescale(L, -1))
  for c in [K(1), K(-1), a, -a]
    M = rescale(L, c)
    fl, d = can_scale_totally_positive(M)
    @test fl
    @test is_positive_definite(rescale(M, d))
    @test is_definite(M) == (c in [K(1), K(-1)])
  end
  I = lattice(quadratic_space(K, K[1 0; 0 -1]))
  @test can_scale_totally_positive(I) == (false, zero(K))
  @test !is_negative_definite(I)

  # the fixed field is not totally real, resp. the extension not CM
  F, _ = number_field(x^2 + 5, "c")
  @test !can_scale_totally_positive(lattice(quadratic_space(F, 2)))[1]
  Kt, t = polynomial_ring(K, "t")
  E, _ = number_field(t^2 - 2, "b")
  @test !can_scale_totally_positive(lattice(hermitian_space(E, 2)))[1]

  aL = a * L
  @test aL == L * a
  @test aL == lattice(V, a * identity_matrix(K, 2))
  @test is_sublattice(L, aL) && aL != L
  @test volume(aL) == a^4 * volume(L)

  La = L^a
  @test gram_matrix(rational_span(La)) == a * gram_matrix(rational_span(L))
  @test pseudo_matrix(La) == pseudo_matrix(L)

  fl, s = is_modular(lattice(quadratic_space(K, K[2 0; 0 2])))
  @test fl && s == fractional_ideal(OK, 2 * OK)
  @test !is_modular(lattice(quadratic_space(K, K[2 0; 0 1])))[1]

  M1 = lattice(V, K[2 0; 0 1])
  M2 = lattice(V, K[1 0; 0 a])
  @test intersect(M1, M2) == lattice(V, K[2 0; 0 a])
end

@testset "Local basis matrix: keyword and errors" begin
  # unsupported types and primes of a foreign field are rejected
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  OK = maximal_order(K)
  Kt, t = polynomial_ring(K, "t")
  E, b = number_field(t^2 + 1, "b")
  p = prime_decomposition(OK, 11)[1][1]
  V = quadratic_space(K, K[1 0; 0 a + 3])
  P = fractional_ideal(OK, p)
  for L in [lattice(V, pseudo_matrix(K[1 0; 1 1], [P, inv(P)])),
            lattice(hermitian_space(E, 2))]
    B = local_basis_matrix(L, p; type = :submodule)
    M = lattice(ambient_space(L), B)
    @test is_sublattice(L, M)
    if L isa QuadLat
      @test valuation(volume(M), p) == valuation(volume(L), p)
    end
    @test_throws "Not implemented" local_basis_matrix(L, p;
                                                      type = :supermodule)
    @test_throws ErrorException local_basis_matrix(L, p; type = :foo)
  end
  F, _ = number_field(x^2 + 5, "c")
  q = prime_decomposition(maximal_order(F), 3)[1][1]
  @test_throws ErrorException local_basis_matrix(lattice(V), q)
end

@testset "Scaling pseudo matrices by ideals" begin
  # a * M scales the coefficient ideals and keeps the matrix
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 + 5, "a")
  OK = maximal_order(K)
  Kt, t = polynomial_ring(K, "t")
  E, b = number_field(t^2 + 1, "b")
  OE = maximal_order(E)
  for (O, F) in [(OK, K), (OE, E)]
    p = prime_decomposition(O, 3)[1][1]
    P = fractional_ideal(O, p)
    pm = pseudo_matrix(F[1 2; 0 1], [P, inv(P)])
    for I in (p, P)
      M = I * pm
      @test matrix(M) == matrix(pm)
      @test coefficient_ideals(M) == [P^2, P * inv(P)]
    end
  end
end

@testset "Hermitian structures: optional arguments" begin
  # lattices not of full rank, isometries in lattice coordinates, given E
  A2 = root_lattice(:A, 2)
  f = QQ[0 1; -1 -1]
  H, res = hermitian_structure_with_transfer_data(A2, f)
  E = base_field(H)
  H2 = hermitian_structure(A2, f; E)
  @test base_field(H2) === E
  @test rank(H2) == 1
  @test gram_matrix(rational_span(H2)) == gram_matrix(rational_span(H))
  E5, _ = cyclotomic_field_as_cm_extension(5)
  @test_throws ArgumentError hermitian_structure(A2, f; E = E5)

  B = QQ[1 1; 0 1]
  L = lattice(ambient_space(A2), B)
  fB = B * f * inv(B)
  H, res = hermitian_structure_with_transfer_data(L, fB;
                                          ambient_representation = false)
  @test trace_lattice_with_isometry(H, res) == (L, f)

  V = quadratic_space(QQ, QQ[2 -1 0; -1 2 0; 0 0 1])
  N = lattice(V, QQ[1 0 0; 0 1 0])
  f3 = QQ[0 1 0; -1 -1 0; 0 0 1]
  for (g, amb) in [(f3, true), (f, false)]
    H, res = hermitian_structure_with_transfer_data(N, g;
                                            ambient_representation = amb)
    M, h = trace_lattice_with_isometry(H, res)
    @test gram_matrix(M) == gram_matrix(N)
    @test h == f
  end
  N = lattice(quadratic_space(QQ, 3), QQ[1 0 0; 0 1 0])
  @test_throws ArgumentError hermitian_structure(N, QQ[0 0 1; 1 0 0; 0 1 0])
end

@testset "Automorphisms and isometry: remaining cases" begin
  # check keyword, Bacher polynomials, indefinite lattices, mixed types
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  Kt, t = polynomial_ring(K, "t")
  E, b = number_field(t^2 + 1, "b")
  V = quadratic_space(K, K[2 1; 1 2])
  L = lattice(V)
  G = gram_matrix(rational_span(L))
  gens1 = automorphism_group_generators(L; ambient_representation = false,
                                        check = true)
  @test all(g -> g * G * transpose(g) == G, gens1)
  @test automorphism_group_order(L) == 12
  M = lattice(V, K[1 1; 0 1])
  gens2 = automorphism_group_generators(M; depth = 1, bacher_depth = 1)
  @test all(g -> g * gram_matrix(V) * transpose(g) == gram_matrix(V), gens2)
  @test automorphism_group_order(M) == 12

  Vi = quadratic_space(K, K[1 0 0; 0 1 0; 0 0 -1])
  Li = lattice(Vi)
  @test !is_definite(Li)
  @test is_isometric(Li, lattice(Vi, K[1 1 0; 0 1 0; 0 0 1]))
  @test !is_isometric(Li, rescale(Li, 2))
  Hi = lattice(hermitian_space(E, E[1 0; 0 -1]))
  @test is_isometric(Hi, lattice(ambient_space(Hi), E[1 b; 0 1]))
  @test !is_isometric(Hi, lattice(hermitian_space(E, E[1 0; 0 -2])))

  # indefinite genus with three classes
  Q, _ = rationals_as_number_field()
  Qt, u = polynomial_ring(Q, "u")
  F, c = number_field(u^2 + 23, "c")
  H3 = lattice(hermitian_space(F, F[1 0; 0 -1]))
  @test length(genus_representatives(H3)) == 3
  @test_throws "not yet implemented" is_isometric(H3,
                                    lattice(ambient_space(H3), F[1 c; 0 1]))

  Z = root_lattice(:A, 2)
  @test_throws "Not implemented" is_isometric_with_isometry(Z, L)
end

@testset "Representatives of hermitian genera: signatures" begin
  # the representative has the prescribed signatures at the real places of a
  # real quadratic base field
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  Kt, t = polynomial_ring(K, "t")
  E, _ = number_field(t^2 + 1, "b")
  K1, a1 = number_field(x^2 - 3 * x + 1, "a")
  K1t, t1 = polynomial_ring(K1, "t")
  E1, _ = number_field(t1^2 + 1, "b")
  for D in [[E(1), E(a)], [E(1), E(-a)], [E1(1), E1(2 * a1 - 3)]]
    L = lattice(hermitian_space(parent(D[1]), diagonal_matrix(D)))
    G = genus(L)
    M = representative(G; recompute = true)
    @test genus(M) == G
    F = base_field(base_field(L))
    for p in real_places(F)
      @test count(d -> sign(d, p) == -1, diagonal(rational_span(M))) ==
            count(d -> sign(F(d), p) == -1, D)
    end
  end

  p = prime_decomposition(maximal_order(K), 3)[1][1]
  @test isempty(hermitian_local_genera(E, p, 2, nothing, 1, 0))
  for (rk, m) in [(0, 1), (1, 2), (2, 2)]
    Gs = hermitian_local_genera(E, p, rk, nothing, 0, m)
    @test all(g -> rank(g) == rk, Gs)
    @test length(Gs) == binomial(rk + m, m)
    @test allunique(Gs)
  end
end

@testset "Number field lattices with forms" begin
  # Check pseudo-basis coordinates, trace forms and the hermitian involution.
  _, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 5, "a")
  E, b = number_field(x^2 + 5, "b")
  _, y = polynomial_ring(K, "y")
  Erel, brel = number_field(y^2 + 1, "brel")
  for (F, c, constructor) in ((K, a, quadratic_lattice),
                             (E, b, hermitian_lattice),
                             (Erel, brel, hermitian_lattice))
    G = identity_matrix(F, 3)
    B = matrix(F, [1 c 0; 0 2 0])
    L = constructor(F, B; gram = G)
    invol = involution(L)
    Bstar = map_entries(invol, transpose(B))
    H = matrix(F, [1 c 3; 0 2 4; 5 6 7])
    HB = B * H * Bstar
    A = @inferred lattice_with_forms(L, [H]; ambient = true)
    C = lattice_with_forms(L, [HB])
    @test (@inferred lattice(A)) === L
    @test A.forms == C.forms
    @test is_isometric(A, C)
    fl, T = is_isometric_with_isometry(A, C)
    @test fl
    @test T * HB * map_entries(invol, transpose(T)) == HB
    @test_throws ArgumentError lattice_with_forms(L, [HB]; ambient = true)
    @test_throws ArgumentError lattice_with_forms(L, [H])
    @test_throws ArgumentError is_isometric(A, lattice_with_forms(L, []))

    U = matrix(F, [1 c; 0 1])
    M = constructor(F, U * B; gram = G)
    D = lattice_with_forms(M, [U * HB * map_entries(invol, transpose(U))])
    for (X, Y) in ((A, D), (D, A))
      fl, T = is_isometric_with_isometry(X, Y)
      @test fl
      Tstar = map_entries(invol, transpose(T))
      @test T * gram_matrix(rational_span(Y.lattice)) * Tstar ==
            gram_matrix(rational_span(X.lattice))
      @test T * Y.forms[1] * Tstar == X.forms[1]
    end
    @test !is_isometric(A, lattice_with_forms(L, [2 * HB]))
    @test automorphism_group_order(A) == automorphism_group_order(D)
    gs = automorphism_group_generators(A; ambient_representation = false)
    @test all(g * HB * map_entries(invol, transpose(g)) == HB for g in gs)
    @test automorphism_group_order(A; algorithm = :partition_backtrack) ==
          automorphism_group_order(A)
    fl, T = is_isometric_with_isometry(A, D; algorithm = :partition_backtrack)
    @test fl
    @test T * D.forms[1] * map_entries(invol, transpose(T)) == HB
    gs = automorphism_group_generators(A)
    @test all(g * G * map_entries(invol, transpose(g)) == G for g in gs)
    @test all(B * g * H * map_entries(invol, transpose(g)) * Bstar == HB
              for g in gs)

    L = constructor(F; gram = identity_matrix(F, 2))
    G = gram_matrix(rational_span(L))
    order = automorphism_group_order(L)
    for H in (G, c * G, zero_matrix(F, 2, 2))
      A = lattice_with_forms(L, [H])
      @test automorphism_group_order(A) == order
      @test is_isometric(A, A)
    end
    H = diagonal_matrix(F, [1, 2])
    A = lattice_with_forms(L, [H])
    gs = automorphism_group_generators(L; ambient_representation = false)
    full_group = Hecke.closure(gs, *, identity_matrix(F, 2))
    @test automorphism_group_order(A) ==
          count(g -> g * H * map_entries(invol, transpose(g)) == H, full_group)
    @test automorphism_group_order(L) == order
    @test automorphism_group_order(lattice_with_forms(L, [])) == order
    @test automorphism_group_generators(lattice_with_forms(L, [])) ==
          automorphism_group_generators(L)
    @test is_isometric(lattice_with_forms(L, []), lattice_with_forms(L, []))
    @test is_isometric(lattice_with_forms(L, []), lattice_with_forms(L, []);
                       algorithm = :partition_backtrack)
    @test is_isometric_with_isometry(lattice_with_forms(L, []),
                                    lattice_with_forms(L, []))[1]
    N = rescale(L, -1)
    @test automorphism_group_order(lattice_with_forms(N, [H])) ==
          automorphism_group_order(A)
    @test !is_isometric(A, lattice_with_forms(N, [H]))
    Z = constructor(F, []; gram = identity_matrix(F, 3))
    ZF = lattice_with_forms(Z, [identity_matrix(F, 3)]; ambient = true)
    @test automorphism_group_order(ZF) == 1
    @test automorphism_group_generators(ZF) == [identity_matrix(F, 3)]
    @test automorphism_group_generators(ZF; ambient_representation = false) ==
          [identity_matrix(F, 0)]
    @test is_isometric_with_isometry(ZF, ZF) == (true, zero_matrix(F, 0, 0))
    for (X, Y) in ((A, ZF), (ZF, A))
      @test is_isometric_with_isometry(X, Y) == (false, zero_matrix(F, 0, 0))
    end
    I = constructor(F; gram = diagonal_matrix(F, [1, -1]))
    IF = lattice_with_forms(I, [H])
    @test_throws ArgumentError automorphism_group_order(IF)
    @test_throws ArgumentError is_isometric(IF, IF)
  end

  O = maximal_order(E)
  I = ideal(O, 2, b + 1)
  B = matrix(E, [1 b; 0 1])
  L = hermitian_lattice(E, pseudo_matrix(B, [I, ideal(O, 1)]))
  invol = involution(L)
  H = matrix(E, [0 b; 1 0])
  A = lattice_with_forms(L, [H]; ambient = true)
  B = basis_matrix_of_rational_span(L)
  C = lattice_with_forms(L, [B * H * map_entries(invol, transpose(B))])
  fl, T = is_isometric_with_isometry(A, C)
  @test fl
  @test T * C.forms[1] * map_entries(invol, transpose(T)) == A.forms[1]
  @test automorphism_group_order(A) == automorphism_group_order(C)
  gs = automorphism_group_generators(A; ambient_representation = false)
  ideals = coefficient_ideals(L)
  @test all(g[i, j] in ideals[j] * inv(ideals[i])
            for g in gs for i in 1:2 for j in 1:2)

  L = quadratic_lattice(K; gram = identity_matrix(K, 2))
  M = hermitian_lattice(E; gram = identity_matrix(E, 2))
  @test_throws ArgumentError is_isometric(lattice_with_forms(L, [QQ[1 0; 0 2]]),
                                        lattice_with_forms(M, [QQ[1 0; 0 2]]))
end
