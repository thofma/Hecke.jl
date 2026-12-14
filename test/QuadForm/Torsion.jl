@testset "Torsion" begin
  # Trivial torsion module
  A = diagonal_matrix(QQFieldElem[1, 1])
  T = Hecke.TorQuadModule(A)
  @test order(T) == 1
  # discriminant_group group of a non full lattice
  L = integer_lattice(2*identity_matrix(ZZ,2))
  S = lattice(ambient_space(L),basis_matrix(L)[1:1,:])
  @test order(discriminant_group(S)) == 4
  @test discriminant_group(S) === discriminant_group(S)
  @test order(discriminant_group(S, 3))==1

  D4_gram = matrix(ZZ, [[2, 0, 0, -1],
                        [0, 2, 0, -1],
                        [0, 0, 2, -1],
                        [-1 ,-1 ,-1 ,2]])

  L = integer_lattice(gram = D4_gram)
  T = @inferred discriminant_group(L)
  @test elem_type(T) == typeof(gens(T)[1])
  @test order(T) == 4
  @test elementary_divisors(T) == ZZRingElem[2, 2]

  S = lattice(ambient_space(L),basis_matrix(L)[2:2,:])
  D = discriminant_group(S)
  D0, _ = sub(D,gens(D)[1:0])
  @test order(D0)==1
  D1, _ = sub(D,gens(D)[1:1])
  @test order(D1)==2

  q1 = discriminant_group(root_lattice(:D,4))
  q2 = discriminant_group(integer_lattice(gram=ZZ[0 2; 2 0]))
  @test Hecke.gram_matrix_quadratic(q1) != Hecke.gram_matrix_quadratic(q2)
  @test Hecke.gram_matrix_bilinear(q1) == Hecke.gram_matrix_bilinear(q2)

  @test sprint(show, q1) isa String
  @test sprint(show, "text/plain", q1) isa String
  @test sprint(show, gens(q1)[1]) isa String
  a,b = gens(q1)
  @test lift(inner_product(a,b)) == 1//2
  @test order(a) == 2
  @test order(0*a) == 1
  AbstractAlgebra.set_name!(q1, "q1")
  f = hom(q1,q1, ZZ[2 0; 0 1])
  @test sprint(show, f) isa String

  ok, c = @inferred has_preimage_with_preimage(f ,b)
  @test ok
  @test b == c
  @test_throws ArgumentError preimage(f,a)
  @test !is_bijective(f)

  T, i = primary_part(q1, 3)
  @test order(T) == 1

  Ld = dual(L)

  T = @inferred torsion_quadratic_module(Ld, L, snf = false)
  @test ngens(T) == 4
  G = gens(T)
  for i in 1:4
    @test T(lift(G[i])) == G[i]
  end

  @test order(-G[1])==order(G[1])
  @test iszero(0*G[1])

  TT, mTT = @inferred sub(T, [T([1, 1//2, 1//2, 1])])
  @test order(TT) == 2

  L = integer_lattice(ZZ[1 0; 0 1])
  M = lattice(ambient_space(L), ZZ[2 0; 0 3])
  T = @inferred torsion_quadratic_module(L, M, gens = [[1, 1]])
  @test order(T) == 6

  @test_throws ArgumentError torsion_quadratic_module(L, M, gens = [[0, 0]])
  @test_throws ArgumentError torsion_quadratic_module(L, M, gens = [[1//2, 0]])
  @test_throws ArgumentError torsion_quadratic_module(L, M, gens = [[1, 1, 2]])
  @test_throws ArgumentError torsion_quadratic_module(L, lattice(ambient_space(L), QQ[1//2 0; 0 0]))

  #primary part of a TorQuadModule
  L = integer_lattice(matrix(ZZ, [[2,0,0],[0,2,0],[0,0,2]]))
  T = Hecke.discriminant_group(L)
  @test basis_matrix(Hecke.cover(Hecke.primary_part(T,ZZRingElem(2))[1])) == matrix(QQ, 3, 3, [1//2, 0, 0, 0, 1//2, 0, 0, 0, 1//2])
  L1 = integer_lattice(identity_matrix(ZZ, 3))
  T1 = torsion_quadratic_module((1//6)*L1, L1)
  @test gram_matrix(Hecke.cover(Hecke.primary_part(T1,ZZRingElem(2))[1])) == matrix(QQ, 3, 3, [1//4, 0, 0, 0, 1//4, 0, 0, 0, 1//4])
  @test ambient_space(Hecke.cover(Hecke.primary_part(T1, exponent(T1))[1]))==ambient_space(Hecke.cover(T1))
  @test Hecke.cover(Hecke.primary_part(T1, exponent(T1))[1]) == Hecke.cover(T1)
  @test gram_matrix(Hecke.cover(Hecke.primary_part(T1, exponent(T1))[1])) == gram_matrix(Hecke.cover(T1))

  #orthogonal submodule to a TorQuadModule
  L = integer_lattice(matrix(ZZ, [[2,0,0],[0,2,0],[0,0,2]]))
  T = Hecke.discriminant_group(L)
  S, i = sub(T, gens(T))
  @test all([preimage(i,i(s))==s for s in gens(S)])
  @test basis_matrix(Hecke.cover(Hecke.orthogonal_submodule(T, S)[1])) == basis_matrix(L)
  L1 = integer_lattice(identity_matrix(ZZ,10))
  T1 = torsion_quadratic_module(L1, 3*L1)
  S1, _ = sub(T1, gens(T1)[1:5])
  @test ambient_space(Hecke.cover(Hecke.orthogonal_submodule(T1, S1)[1])) == ambient_space(L1)

  #checks if a TorQuadModule is degenerate
  @test Hecke.is_degenerate(T) == false
  t = Hecke.TorQuadModule(matrix(QQ,1,1,[1//27]))
  d = sub(t, gens(t)*3)[1]
  @test Hecke.is_degenerate(d) == true

  #test for rescaled torsion quadratic module
  @test Hecke.gram_matrix_quadratic(Hecke.rescale(T, -1)) == matrix(QQ, 3, 3, [7//4,0,0,0,7//4,0,0,0,7//4])
  t = Hecke.TorQuadModule(QQ[1//3 0; 0 1//9])
  @test Hecke.gram_matrix_quadratic(Hecke.rescale(t, -1)) == matrix(QQ, 2, 2, [2//3,0,0,8//9])
  #This form is defined modulo `2`
  @test Hecke.gram_matrix_quadratic(Hecke.rescale(t, 2)) == matrix(QQ, 2, 2, [2//3,0,0,2//9])
  #The next form is defined modulo `3`
  @test Hecke.gram_matrix_quadratic(Hecke.rescale(t, 3)) == matrix(QQ, 2, 2, [1,0,0,1//3])
  #The next form is defined modulo `4`
  @test Hecke.gram_matrix_quadratic(Hecke.rescale(t, 4)) == matrix(QQ, 2, 2, [4//3,0,0,4//9])


  #test for normal form
  L1 = integer_lattice(gram=matrix(ZZ, [[-2,0,0],[0,1,0],[0,0,4]]))
  T1 = Hecke.discriminant_group(L1)
  @test Hecke.gram_matrix_quadratic(normal_form(T1)[1]) == matrix(QQ, 2, 2, [1//2,0,0,1//4])

  L = integer_lattice(gram=QQ[-2 -1 -1 -1 1 1 1 -1 0 0 0 0 0 0 0 0; -1 -2 0 -1 0 0 0 -1 0 0 0 0 0 0 0 0; -1 0 -2 -1 1 1 1 0 0 0 0 0 0 0 0 0; -1 -1 -1 -2 1 1 1 0 0 0 0 0 0 0 0 0; 1 0 1 1 -2 -1 -1 0 0 0 0 0 0 0 0 0; 1 0 1 1 -1 -2 -1 0 0 0 0 0 0 0 0 0; 1 0 1 1 -1 -1 -2 0 0 0 0 0 0 0 0 0; -1 -1 0 0 0 0 0 -2 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 -2 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 -2 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 -2 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 0 -2 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 0 0 -2 0 0 0; 0 0 0 0 0 0 0 0 0 0 0 0 0 -2 0 0; 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -2 0; 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -2])
  D = discriminant_group(L)
  nf = QQ[0 1//2 0 0 0 0 0 0 0 0; 1//2 0 0 0 0 0 0 0 0 0; 0 0 0 1//2 0 0 0 0 0 0; 0 0 1//2 0 0 0 0 0 0 0; 0 0 0 0 0 1//2 0 0 0 0; 0 0 0 0 1//2 0 0 0 0 0; 0 0 0 0 0 0 0 1//2 0 0; 0 0 0 0 0 0 1//2 0 0 0; 0 0 0 0 0 0 0 0 1//2 0; 0 0 0 0 0 0 0 0 0 3//2]
  @test Hecke.gram_matrix_quadratic(normal_form(D)[1]) == nf


  L1 = integer_lattice(gram=ZZ[-4 0 0; 0 4 0; 0 0 -2])
  AL1 = discriminant_group(L1)
  L2 = integer_lattice(gram=ZZ[-4 0 0; 0 -4 0; 0 0 2])
  AL2 = discriminant_group(L2)
  n1 = normal_form(AL1)[1]
  g1 = QQ[1//2   0   0;
            0 1//4   0;
            0   0 5//4]
  @test Hecke.gram_matrix_quadratic(n1) == g1
  @test gram_matrix_bilinear(first(normal_form(AL1; as_bilinear_module=true))) == gram_matrix_quadratic(first(normal_form(Hecke._as_finite_bilinear_module(AL1))))
  n2 = normal_form(AL2)[1]
  @test Hecke.gram_matrix_quadratic(n2) == g1
  @test gram_matrix_bilinear(first(normal_form(AL2; as_bilinear_module=true))) == gram_matrix_quadratic(first(normal_form(Hecke._as_finite_bilinear_module(AL2))))
  L3 = integer_lattice(gram=matrix(ZZ, [[2,0,0,-1],[0,2,0,-1],[0,0,2,-1],[-1,-1,-1,2]]))
  T=torsion_quadratic_module((1//6)*dual(L3), L3)
  n3 = normal_form(T)[1]
  g3 = QQ[1//6 1//12      0     0     0     0     0     0;
          1//12 1//6      0     0     0     0     0     0;
            0     0   1//12 1//24     0     0     0     0;
            0     0   1//24 1//12     0     0     0     0;
            0     0       0     0   2//9    0     0     0;
            0     0       0     0     0    2//9   0     0;
            0     0       0     0     0     0    2//9   0;
            0     0       0     0     0     0     0   2//9]
  @test Hecke.gram_matrix_quadratic(n3) == g3
  T2 = torsion_quadratic_module((1//6)*dual(L3), L3, modulus=QQFieldElem(1//36))
  n4 = normal_form(T2)[1]
  g4 = QQ[1//36 1//72;
          1//72 1//36]
  @test Hecke.gram_matrix_quadratic(n4) == g4
  q = QQ[1//2 0 1//2 1//2; 0 1//2 0 1//2; 1//2 0 1//8 5//16; 1//2 1//2 5//16 27//16]
  d = torsion_quadratic_module(q)
  nf = normal_form(d)[1]
  @test Hecke.gram_matrix_quadratic(nf) == QQ[1//2 0 0 0; 0 1//2 0 0; 0 0 3//16 0; 0 0 0 7//16]

  #test for brown invariant
  L1 = integer_lattice(gram=matrix(ZZ, [[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]]))
  T1 = discriminant_group(L1)
  @test Hecke.brown_invariant(T1) == 4
  L2 = integer_lattice(matrix(ZZ, 2,2,[4,2,2,4]))
  T2 = Hecke.discriminant_group(L2)
  @test Hecke.brown_invariant(T2) == 2
  L3 = integer_lattice(gram=matrix(ZZ, [[1,0,0],[0,1,0],[0,0,1]]))
  T3 = torsion_quadratic_module((1//10)*L3, L3)
  @test_throws ArgumentError Hecke.brown_invariant(T3)


  #test for genus
  L = integer_lattice(gram=diagonal_matrix(ZZRingElem[1,2,3,4]))
  D = discriminant_group(L)
  @test genus(D, (4,0)) == genus(L)
  L1 = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  T1 = discriminant_group(L1)
  @test genus(T1, (6,0)) == genus(L1)

  B = matrix(QQ, 8, 8 ,[2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3//2, 1//2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1//2, 0, 1//2, 0, 0, 2//3, 1//6]);
  G = matrix(QQ, 8, 8 ,[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, -42]);
  L = integer_lattice(B, gram = G);

  T = discriminant_group(L)
  @test genus(T, signature_tuple(L)[[1,3]]) == genus(L)
  T2 = Hecke._as_finite_bilinear_module(T)
  @test genus(T2, signature_tuple(L)[[1,3]]; parity = 2) == genus(L)

  B = matrix(QQ, 7, 7 ,[2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1//2, 1//2, 1//2, 0, 1//2, 0, 0, 1//2, 1, 1//2, 3//2, 0, 1//2, 0, 1//2, 1, 1//2, 1, 0, 0, 1//2]);
  G = matrix(QQ, 7, 7 ,[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -10]);
  L = integer_lattice(B, gram = G);

  T = discriminant_group(L)
  @test genus(T, signature_tuple(L)[[1,3]]) == genus(L)
  T2 = Hecke._as_finite_bilinear_module(T)
  @test genus(T2, signature_tuple(L)[[1,3]]; parity = 2) == genus(L)

  #test for is_genus
  L = integer_lattice(gram=diagonal_matrix(ZZRingElem[1,2,3,4]))
  D = discriminant_group(L)
  @test is_genus(D, (4,0))
  L1 = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  T1 = discriminant_group(L1)
  @test is_genus(T1, (6,0)) == true
  @test is_genus(T1, (4,2)) == false
  @test is_genus(T1, (16,2)) == true
  @test is_genus(T1, (5,1)) == false
  G = genus_from_gram(diagonal_matrix(ZZRingElem[2, 6, 6]))
  D = discriminant_group(G)
  @test is_genus(D, (2,0)) == false
  @test is_genus(D, (3,0)) == true

  B = matrix(QQ, 7, 7 ,[2, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1//2, 13//2, 1//2, 1//2, 1, 0, 0, 3//2, 3, 0, 1//2, 1//2, 1//2, 0, 1, 5//2, 1//2, 0, 0, 0, 1//2]);
  G = matrix(QQ, 7, 7 ,[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -38]);
  L = integer_lattice(B, gram = G);

  T = discriminant_group(L)
  @test is_genus(T, signature_tuple(L)[[1,3]]; parity = 1)

  B = matrix(QQ, 6, 6 ,[2, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 1, 6, 1, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1//2, 9, 1//2, 0, 0, 1//2]);
  G = matrix(QQ, 6, 6 ,[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2]);
  L = integer_lattice(B, gram = G);

  T = discriminant_group(L)
  @test is_genus(T, signature_tuple(L)[[1,3]]; parity = 1)

  N, i = normal_form(D)
  @test N === normal_form(N)[1]
  j = inv(i)
  @test all(g == i(j(g)) for g in gens(N))

  # iterator
  gen = integer_genera((0,6), 2^3*3^3*5^2)
  disc = discriminant_group.(gen)
  @test all(T -> length(collect(T)) == order(T), disc)

  # radical_quadratic
  q = zero_matrix(QQ, 4, 4)
  q[3,3]=q[4,4]=1; q[1,3]=q[2,4]=q[3,1]=q[4,2]=1//2
  t = torsion_quadratic_module(q)
  k = sub(t,gens(t)[3:4])
  @test order(radical_quadratic(k[1])[1])==2

  D = discriminant_group(integer_lattice(gram=ZZ[60*5;]))
  s = sub(D,[10*D[1],30*D[1],60*D[1]])[1]
  @test order(radical_quadratic(s)[1])==5
  D = discriminant_group(integer_lattice(gram=diagonal_matrix([4,4,4,4])))
  s = sub(D,[sum(gens(D))])[1]
  @test order(radical_quadratic(s)[1])==2


  # isometry
  L = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  T = discriminant_group(L)
  N, S = normal_form(T)
  bool, phi = @inferred is_isometric_with_isometry(T, N)
  @test bool
  @test S.map_ab == phi.map_ab
  _, phi = is_isometric_with_isometry(T, T)
  @test phi.map_ab == id_hom(T).map_ab
  rq, _ = radical_quadratic(T)
  @test is_isometric_with_isometry(rq, torsion_quadratic_module(QQ[2;]))[1]
  Tsub, _ = sub(T, [T[1]])
  @test is_semi_regular(Tsub)
  @test !is_isometric_with_isometry(T, Tsub)[1]
  @test !is_anti_isometric_with_anti_isometry(T, Tsub)[1]
  @test_throws ArgumentError is_isometric_with_isometry(T, rescale(T, 1//2))

  Tsub, _ = sub(T, [2*T[1], 3*T[2]])
  @test !is_semi_regular(Tsub)
  rq, i = radical_quadratic(Tsub)
  bool, j = @inferred has_complement(i)
  N = domain(j)
  T2, _ = direct_sum(rq, N)
  @test is_degenerate(T2)
  bool, phi = @inferred is_isometric_with_isometry(Tsub, T2)
  @test bool
  @test is_bijective(phi)
  @test !is_anti_isometric_with_anti_isometry(Tsub, T2)[1]
  rq2, _ = radical_quadratic(Tsub) # the same as before but different julia object
  @test is_isometric_with_isometry(rq, rq2)[1]
  @test is_anti_isometric_with_anti_isometry(rq, rq2)[1]

  L = root_lattice(:E, 8)
  @test sprint(show, "text/plain", rescale(discriminant_group(L), 2)) isa String
  agg = automorphism_group_generators(L)
  for f in agg
    if isone(f)
      continue
    end
    L1 = invariant_lattice(L, f)
    L2 = orthogonal_submodule(L, L1)
    qL1 = discriminant_group(L1)
    qL2 = discriminant_group(L2)
    bool, phi = @inferred is_anti_isometric_with_anti_isometry(qL2, qL1)
    @test bool
    LL = overlattice(phi)
    @test det(LL) == 1 && iseven(LL)
  end

  f = matrix(QQ, 8, 8, [-1 0 0 0 0 0 0 0;
                        0 -1 0 0 0 0 0 0;
                        0 0 -1 0 0 0 0 0;
                        0 0 0 -1 0 0 0 0;
                        0 0 0 0 -1 0 0 0;
                        0 0 0 0 0 -1 0 0;
                        0 0 0 0 0 0 -1 0;
                        0 0 0 0 0 0 0 -1])
  Lf = invariant_lattice(L, f)
  @test rank(Lf) == 0
  qLf = discriminant_group(Lf)
  @test modulus_quadratic_form(qLf) == 2

  T = TorQuadModule(matrix(QQ, 1, 1, [1//27]))
  @test Hecke._isometry_non_split_degenerate(T, T)[1]
  T1sub, _ = sub(T, 3*gens(T))
  T2sub, _ = sub(T, 15*gens(T))
  ok, phi = @inferred is_isometric_with_isometry(T1sub, T2sub)
  @test ok
  @test is_bijective(phi)
  @test all(a -> Hecke.quadratic_product(a) == Hecke.quadratic_product(phi(a)), T1sub)
  ok, phi = @inferred is_anti_isometric_with_anti_isometry(T1sub, rescale(T1sub, -1))
  @test ok
  @test is_bijective(phi)
  @test all(a -> Hecke.quadratic_product(a) == (-1)*Hecke.quadratic_product(phi(a)), T1sub)

  # direct sums

  B = matrix(QQ, 3, 3 ,[1, 1, 0, 1, -1, 0, 0, 1, -1])
  G = matrix(QQ, 3, 3 ,[1, 0, 0, 0, 1, 0, 0, 0, 1])
  L1 = integer_lattice(B, gram = G)
  qL1 = discriminant_group(L1)
  Z = torsion_quadratic_module(QQ[1;])
  @test_throws ArgumentError direct_sum(qL1, Z)
  @test_throws ArgumentError direct_product(qL1, rescale(Z, 2))

  B = matrix(QQ, 4, 4 ,[2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 1, 1, 1, 1])
  G = matrix(QQ, 4, 4 ,[1//2, 0, 0, 0, 0, 1//2, 0, 0, 0, 0, 1//2, 0, 0, 0, 0, 1//2])
  L2 = integer_lattice(B, gram = G)
  qL2 = discriminant_group(L2)
  Z = torsion_quadratic_module(QQ[2;])
  q, _ = @inferred direct_product(qL2, Z)
  @test is_isometric_with_isometry(q, qL2)[1]
  @test modulus_bilinear_form(q) == modulus_bilinear_form(qL2)
  @test modulus_quadratic_form(q) == modulus_quadratic_form(Z)

  L3, _ = direct_product(L1, L2)
  qL3 = discriminant_group(L3)

  q, inj = @inferred direct_sum(qL1, qL2)
  qL1inq, qL2inq = inj
  @test is_injective(qL1inq) && is_injective(qL2inq)
  bool, _ = is_isometric_with_isometry(qL3, q)
  @test bool

  # primary/elementary

  L = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  T = discriminant_group(L)
  Tsub, _ = sub(T, [2*T[1], 3*T[2]])
  @test !is_primary_with_prime(Tsub)[1]
  bool, p = @inferred is_primary_with_prime(T)
  @test !bool && p == -1
  @test is_primary(primary_part(T, 2)[1], 2)
  @test !is_elementary(primary_part(T, 3)[1], 3)

  for i in [6,7,8]
    L = root_lattice(:E, i)
    qL = discriminant_group(L)
    @test is_elementary(qL, 9-i)
  end
  L = biproduct(root_lattice(:A, 7), root_lattice(:D, 7))[1]
  qL = discriminant_group(L)
  @test is_primary(qL, 2) && !is_elementary(qL, 2)

  # Additional direct sum
  list_lat = [root_lattice(:A, i) for i in 1:7]
  list_quad = discriminant_group.(list_lat)
  S, inj, proj = biproduct(list_quad)
  @test order(S) == prod(order.(list_quad))
  for i in 1:7, j in 1:7
    f = compose(inj[i], proj[j])
    m = f.map_ab.map
    @test i == j ? isone(m) : iszero(m)
  end

  T = discriminant_group(root_lattice(:D, 6))
  S, inj, proj = @inferred biproduct(T, T, T)

  U2 = hyperbolic_plane_lattice(2)
  q = discriminant_group(U2)
  qq, qqinq = sub(q, [q[1]+q[2]])
  ok, qqqinq = has_complement(qqinq)
  @test ok
  @test is_isometric_with_isometry(qq + domain(qqqinq), q)[1]

  # Smith normal form
  L = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  T = discriminant_group(L)
  Tsub, _ = sub(T, [T[1]+T[2], T[1]-T[2]])
  @test !is_snf(Tsub)
  S, f = @inferred snf(Tsub)
  @test is_snf(S)

  # trivial element
  L = root_lattice(:E, 7)
  qL = discriminant_group(L)
  a = @inferred id(qL)
  @test iszero(a)
  @test qL(matrix(QQ, 1, 7, lift(qL[1]))) == qL[1]


  # totally isotropic check
  V = quadratic_space(QQ, QQ[2 0 -1 0; 0 2 -1 0; -1 -1 2 -1; 0 0 -1 2])
  L = lattice(V, 2*identity_matrix(ZZ, 4))
  T = discriminant_group(L)
  S, = sub(T, [T([1, 0, 0, 0]), T([0, 1, 0, 0]), T([0, 0, 1, 0]), T([0, 0, 0, 1])])
  @test @inferred is_totally_isotropic(S)
  @test @inferred !is_totally_isotropic(T)

  # submodules
  T = torsion_quadratic_module(QQ[1//2 1//4; 1//4 1//2])
  @test length(collect(submodules(T, order = 2))) == 3
  @test length(collect(stable_submodules(T, [id_hom(T)], quotype = [2]))) == 3
end


@testset "Maps functionalities" begin

  L = rescale(root_lattice(:A, 3), 15)
  qL = discriminant_group(L)
  f = id_hom(qL)
  fab = @inferred abelian_group_homomorphism(f)
  @test all(a -> fab(data(a)) == data(f(a)), gens(qL))
  M = @inferred matrix(f)
  @test isone(M)

  f = @inferred trivial_morphism(qL)
  @test iszero(matrix(f))

  N, qLtoN = normal_form(qL)
  f = @inferred zero(qLtoN)
  @test domain(f) === qL
  @test codomain(f) === N
  @test iszero(matrix(f))

  K, KtoqL = @inferred kernel(qLtoN)
  @assert order(K) == 1
  K, KtoqL = kernel(f)
  @assert order(K) == order(qL)
  @assert isone(matrix(KtoqL))

  m = matrix(QQ, 3, 3, [ 0  1  1;
                        -1 -1 -1;
                         1  1  0])  # this has order 4
  f = hom(qL, qL, TorQuadModuleElem[qL(lift(a)*m) for a in gens(qL)]) # This has also order 4!
  p = minpoly(m) # p = (X^2+1)(X+1)

  @test iszero(matrix(p(f)))
  @test iszero(p(abelian_group_homomorphism(f))) #trivia for test coverage
  @test !iszero(matrix(p(-f)))
  @test iszero(matrix(f-f))
  @test iszero(matrix(f*order(qL)))
  @test isone(matrix(f^4))
  @test !isone(matrix(f^2))
  @test abelian_group_homomorphism(f) == abelian_group_homomorphism(f^5)
  @test abelian_group_homomorphism(f*4) == abelian_group_homomorphism(f)*4 #trivia for test coverage

  Zx, x = ZZ["x"]
  @test matrix((x-1)(f)) == matrix(f) - 1
  @test x(abelian_group_homomorphism(f)).map == matrix(f) #trivia for test coverage

  T = torsion_quadratic_module(QQ[1//2 1//4; 1//4 1//2])
  f = id_hom(T)
  @test is_isometry(f)
  @test !is_anti_isometry(f)

  f = hom(T, T, [gen(T, 1) + gen(T, 2), 3*gen(T, 1) + 2*gen(T, 2)])
  @test is_anti_isometry(f)
  @test !is_isometry(f)
end

@testset "Equality and hashes" begin
  L = root_lattice(:E, 7)
  T = discriminant_group(L)
  T2, _ = sub(T, gens(T))
  @test T == T2
  @test length(unique!([T, T2])) == 1
  @test length(unique!([T[1], -T[1]])) == 1
  f = id_hom(T)
  g = hom(T, T, gens(T))
  h = hom(T, T, 3 * matrix(f))
  @test @inferred(f == f)
  @test @inferred(f == g)
  @test f == h
  @test f != zero(f)
  @test f != id_hom(T2)
  U = rescale(T, -1)
  @test f != hom(U, T, gens(T))
  @test f != hom(T, U, gens(U))
  @test hash(f) == hash(g) == hash(h)
  @test hash(f, UInt(123)) == hash(h, UInt(123))
  @test length(unique!([f, g, h])) == 1
  @test Dict(f => 1)[h] == 1
  @test matrix(h) == 3 * matrix(f)

  S = torsion_quadratic_module(Hecke.cover(T), Hecke.relations(T); snf=false)
  f = id_hom(S)
  g = hom(S, S, 3 * matrix(f))
  @test f == g
  @test hash(f) == hash(g)
  @test Dict(f => 1)[g] == 1
end

@testset "Map with trivial torsion quadratic modules" begin
  q = discriminant_group(integer_lattice(; gram=matrix(QQ, 0, 0, [])))
  q2 = discriminant_group(root_lattice(:E, 6))
  psi = @inferred hom(q, q, gens(q), gens(q))
  @test is_bijective(psi)
  @test psi == id_hom(q)
  @test hash(psi) == hash(id_hom(q))
  phi = @inferred hom(q, q2, elem_type(q2)[])
  @test is_injective(phi)
end

@testset "Isometric as bilinear modules" begin
  T1 = torsion_quadratic_module(QQ[4//5 0; 0 1//5])
  T2 = torsion_quadratic_module(QQ[2//5 0; 0 2//5])
  @test first(is_isometric_with_isometry(T1, T2; as_bilinear_module=true))
end
  
@testset "Torsion subgroups" begin
  L = rescale(root_lattice(:A, 4), 18)
  q = discriminant_group(L)
  @test first(torsion_subgroup(q, 2)) == first(primary_part(q, 2))
  @test iszero(gram_matrix_quadratic(first(torsion_subgroup(q, 3))))
end

@testset "More using as_bilinear_module" begin
  q = discriminant_group(root_lattice(:A, 1))
  q2 = rescale(q, -1)
  @test is_genus(q2, (1, 0); as_bilinear_module=true)
end

@testset "Elements, printing and maps of torsion quadratic modules" begin
  # membership, coercion errors, printing of elements, sums of maps
  L = root_lattice(:A, 2)
  T = discriminant_group(L)
  D = discriminant_group(root_lattice(:D, 4))
  x = gen(T, 1)
  S, i = sub(T, [2*x])
  @test x in S
  @test !(x in discriminant_group(rescale(L, 2)))
  @test x != gen(discriminant_group(root_lattice(:A, 2)), 1)
  @test representative(x) == lift(x)
  @test gram_matrix_bilinear(T) == QQ[2//3;]
  @test gram_matrix_bilinear(T) == QQ[2//3;]
  T0 = discriminant_group(integer_lattice(; gram = zero_matrix(QQ, 0, 0)))
  @test_throws ErrorException T0([])

  @test sprint(show, x) == "[1]"
  @test sprint(show, x; context = :supercompact => true) ==
        "Element of finite quadratic module"
  s = sprint(show, MIME"text/plain"(), x)
  @test occursin("of finite quadratic module: Z/3 -> Q/2Z", s)
  @test occursin("with component [1]", s)
  s = sprint(show, MIME"text/plain"(), gen(D, 1))
  @test occursin("with components [1 0]", s)

  f = hom(T, T, [2*x])
  @test is_surjective(f)
  @test !is_surjective(hom(T, T, [0*x]))
  @test (f + f)(x) == 4*x
  @test is_zero((f + id_hom(T))(x))
  @test_throws ArgumentError f + id_hom(D)
  @test_throws ArgumentError hom(D, T, [0*x, 0*x]) + id_hom(D)

  # f is the multiplication by 2 and 1//2 = 2 modulo 3
  Qx, t = QQ["t"]
  @test is_zero(evaluate(t^2 + 1//2, f)(x))
  @test (t + 1//2)(f)(x) == x

  @test length(collect(subgroups(D))) == length(collect(submodules(D))) == 5
  @test length(collect(subgroups(D; order = 2))) == 3
end

@testset "Isotropy and isometry checks" begin
  # is_totally_isotropic needs both forms to vanish, isometries respect q
  U = discriminant_group(rescale(hyperbolic_plane_lattice(), 4))
  u, v = gens(U)
  @test is_totally_isotropic(sub(U, [2*u, 2*v])[1])
  @test !is_totally_isotropic(sub(U, [u, 2*v])[1])
  @test is_totally_isotropic(sub(U, [u])[1])

  A = discriminant_group(integer_lattice(; gram = QQ[2;]))
  B = discriminant_group(integer_lattice(; gram = QQ[-2;]))
  h = hom(A, B, [gen(B, 1)])
  @test !is_isometry(h)
  @test is_anti_isometry(h)
  @test is_isometry(h; as_bilinear_module = true)
end

@testset "Brown invariant and Milgram's formula" begin
  # the Brown invariant is the signature modulo 8 of an even lattice
  for G in [QQ[2 -1; -1 2], QQ[-2 1; 1 -2], QQ[10;], QQ[-10;], QQ[6;],
            QQ[-6;], QQ[14 0; 0 2], QQ[0 2; 2 0], QQ[0 4; 4 0], QQ[4 2; 2 4]]
    L = integer_lattice(; gram = G)
    p, _, n = signature_tuple(L)
    @test brown_invariant(discriminant_group(L)) == mod(p - n, 8)
  end
  T = discriminant_group(integer_lattice(; gram = QQ[1 0; 0 3]))
  @test_throws ArgumentError brown_invariant(T)
end

@testset "Genus of a torsion quadratic module" begin
  # existence of a genus with given signatures and discriminant form
  L = root_lattice(:A, 2)
  T = discriminant_group(L)
  fl, G = is_genus_with_genus(T, (2, 0))
  @test fl
  @test G == genus(L)
  @test !is_genus_with_genus(T, (0, 2))[1]
  @test !is_genus(T, (1, 0))
  @test !is_genus(T, (-1, 3))
  @test !is_genus(T, (2, 0); parity = 3)
  fl, G = is_genus_with_genus(T, (4, 0); parity = 1)
  @test fl
  @test !is_even(G)
  @test signature_pair(G) == (4, 0)
  @test abs(det(G)) == 3
  @test !is_genus(rescale(T, 2), (2, 0))
  M = integer_lattice(; gram = QQ[4;])
  T4 = torsion_quadratic_module(M, 2*M; modulus = 1, modulus_qf = 4)
  @test !is_genus(T4, (1, 0))
end

@testset "Isometry tests for degenerate torsion quadratic modules" begin
  # modules with radical: split and non-split cases, quadratic and bilinear
  A1 = integer_lattice(; gram = QQ[2;])
  A1d = dual(A1)
  B = integer_lattice(; gram = QQ[3//2;])
  T2 = discriminant_group(A1)
  T4 = discriminant_group(integer_lattice(; gram = QQ[4;]))
  D4 = discriminant_group(root_lattice(:D, 4))
  # R is Z/2 with trivial forms, W1 and W3 are Z/4 with q(x) = 1/2, 3/2
  R = torsion_quadratic_module(A1, 2*A1; modulus = 1, modulus_qf = 2)
  W1 = torsion_quadratic_module(A1d, 4*A1d; modulus = 1, modulus_qf = 2)
  W3 = torsion_quadratic_module(B, 4*B; modulus = 1, modulus_qf = 2)
  @test !is_semi_regular(R)
  @test !is_semi_regular(W1)

  @test !is_isometric_with_isometry(D4, T4)[1]
  @test !is_isometric_with_isometry(R, T2)[1]
  T3 = discriminant_group(root_lattice(:A, 2))
  T3odd = discriminant_group(integer_lattice(; gram = QQ[3;]))
  @test !is_isometric_with_isometry(T3, T3odd)[1]

  # non-split radicals
  @test !is_isometric_with_isometry(W1, W3)[1]
  fl, phi = is_isometric_with_isometry(W1, W3; as_bilinear_module = true)
  @test fl
  @test is_bijective(phi)
  @test is_isometry(phi; as_bilinear_module = true)
  @test !is_isometry(phi)
  W = torsion_quadratic_module(A1d, 4*A1d; modulus = 1, modulus_qf = 2)
  fl, phi = is_isometric_with_isometry(W1, W)
  @test fl
  @test is_bijective(phi)
  @test is_isometry(phi)

  # radicals of different size
  X1, = direct_sum(R, R, T2)
  X2, = direct_sum(R, T2, T2)
  @test elementary_divisors(X1) == elementary_divisors(X2)
  @test !is_isometric_with_isometry(X1, X2)[1]
  @test !is_isometric_with_isometry(X1, X2; as_bilinear_module = true)[1]

  # only one of the radicals splits
  Y1, = direct_sum(W1, T2)
  Y2, = direct_sum(R, T4)
  @test elementary_divisors(Y1) == elementary_divisors(Y2)
  @test !is_isometric_with_isometry(Y1, Y2)[1]

  # split radicals
  fl, phi = is_isometric_with_isometry(direct_sum(R, T2)[1],
                                       direct_sum(T2, R)[1])
  @test fl
  @test is_bijective(phi)
  @test is_isometry(phi)
end

@testset "Direct sums and normal forms as bilinear modules" begin
  # the quadratic moduli may differ when the quadratic forms are forgotten
  T = discriminant_group(root_lattice(:A, 2))
  To = discriminant_group(integer_lattice(; gram = QQ[3;]))
  @test_throws ArgumentError direct_sum(T, To)
  S, inj = direct_sum(T, To; as_bilinear_module = true)
  @test modulus_quadratic_form(S) == modulus_bilinear_form(S) == 1
  @test order(S) == 9
  @test gram_matrix_bilinear(S) == diagonal_matrix(QQ, [2//3, 1//3])
  D = discriminant_group(root_lattice(:D, 4))
  N, = normal_form(D; as_bilinear_module = true)
  NN, f = normal_form(N; as_bilinear_module = true)
  @test NN === N
  @test is_bijective(f)
end

@testset "Torsion quadratic modules as bilinear modules" begin
  # A module whose quadratic form is determined by its bilinear form is
  # returned unchanged; otherwise only the quadratic form is forgotten.
  T = discriminant_group(integer_lattice(gram = ZZ[3;]))
  @test modulus_quadratic_form(T) == modulus_bilinear_form(T) == 1
  @test Hecke._as_finite_bilinear_module(T) === T
  T = discriminant_group(root_lattice(:A, 3))
  Tb = Hecke._as_finite_bilinear_module(T)
  @test modulus_quadratic_form(T) == 2 && modulus_quadratic_form(Tb) == 1
  @test gram_matrix_bilinear(Tb) == gram_matrix_bilinear(T)
  @test Hecke._as_finite_bilinear_module(Tb) === Tb
end

@testset "Existence of a genus by the Brown invariant" begin
  # Nikulin's criterion with the Brown invariant against is_genus, over
  # discriminant forms with 2-, 3-, 5- and 7-parts, even and odd
  grams = [gram_matrix(root_lattice(:A, 1)), gram_matrix(root_lattice(:A, 2)),
           gram_matrix(root_lattice(:A, 3)), gram_matrix(root_lattice(:A, 4)),
           gram_matrix(root_lattice(:D, 4)), gram_matrix(root_lattice(:D, 5)),
           gram_matrix(root_lattice(:E, 6)), gram_matrix(root_lattice(:E, 7)),
           gram_matrix(root_lattice(:E, 8)), QQ[0 2; 2 0], QQ[0 3; 3 0],
           QQ[2 0; 0 -2], QQ[4;], QQ[8;], QQ[-2;], QQ[-6;], QQ[8 0; 0 2],
           QQ[2 0; 0 6], QQ[4 0; 0 12], QQ[2 1; 1 4],
           2 * gram_matrix(root_lattice(:D, 4)), QQ[1;], QQ[3;], QQ[1 0; 0 2],
           QQ[3 1; 1 3]]
  for G in grams
    L = integer_lattice(; gram = G)
    T = discriminant_group(L)
    pos, _, neg = signature_tuple(L)
    @test Hecke._is_genus_brown(T, (pos, neg))
    @test Hecke._is_genus_brown(T, (pos + 8, neg))
    for s in 0:6, t in 0:(6 - s)
      @test Hecke._is_genus_brown(T, (s, t)) == is_genus(T, (s, t))
    end
  end
  T = discriminant_group(root_lattice(:E, 8))
  @test Hecke._is_genus_brown(T, (1, 9)) && !Hecke._is_genus_brown(T, (4, 0))
  @test_throws ErrorException Hecke._is_genus_brown(T, (-1, 1))
  @test_throws ArgumentError Hecke._is_genus_brown(rescale(T, 2), (8, 0))
end
