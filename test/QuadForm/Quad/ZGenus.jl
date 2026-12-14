@testset "genus_from_gram" begin
  for A in (ZZ[2 1; 1 2], QQ[1//2 0; 0 -3//5],
            zero_matrix(ZZ, 0, 0), zero_matrix(QQ, 0, 0))
    L = integer_lattice(; gram = A)
    G = genus_from_gram(A)
    @test G == genus(L)
  end
end

@testset "ZZGenus" begin
  A = matrix(ZZ, 2, 2, [1, 1, 1, 1])
  @test (false, 1) == Hecke._iseven(A)
  A = matrix(ZZ, 2, 2, [2, 1, 1, 2])
  @test (true, -1) == Hecke._iseven(A)
  @test iseven(genus_from_gram(A))
  A = matrix(QQ, 1, 2, [1 3])
  @test_throws ArgumentError genus_from_gram(A)
  @test_throws ArgumentError genus_from_gram(A, 3)
  A = matrix(QQ, 2, 2, [1 1; 1 1])
  @test_throws ArgumentError genus_from_gram(A)
  @test_throws ArgumentError genus_from_gram(A, 3)
  A = matrix(QQ, 2, 2, [1 3; 2 0])
  @test_throws ArgumentError genus_from_gram(A)
  @test_throws ArgumentError genus_from_gram(A, 3)

  A = matrix(ZZ, 2, 2, [1, 2, 2, 3])
  @test (false, 1) == Hecke._iseven(A)
  @test (1, ZZ[-1;]) == Hecke._split_odd(A)

  @test length(unique!([genus_from_gram(A), genus_from_gram(A)]))==1
  @test length(unique!([genus_from_gram(A, 2), genus_from_gram(A, 2)]))==1

  A = matrix(ZZ, 2, 2, [1, 2, 2, 3])
  @test (1, ZZ[-1;]) ==  Hecke._split_odd(A)
  @test 0== Hecke._trace_diag_mod_8(A)

  A = matrix(ZZ, 2, 2, [1, 2, 2, 5])
  @test (1, ZZ[1;]) ==  Hecke._split_odd(A)
  @test (false, 1) == Hecke._iseven(A)
  @test 2== Hecke._trace_diag_mod_8(A)

  A = 2*diagonal_matrix(map(ZZ,[1, 2, 3, 4]))
  @test Hecke._p_adic_symbol(A, 2, 2) == [[1, 2, 3, 1, 4], [2, 1, 1, 1, 1], [3, 1, 1, 1, 1]]
  @test Hecke._p_adic_symbol(A, 3, 1) == [[0, 3, 1], [1, 1, -1]]

  A = diagonal_matrix(map(ZZ, [1, 2, 3, 4]))
  @test Hecke._two_adic_symbol(A, 2) == [[0, 2, 3, 1, 4], [1, 1, 1, 1, 1], [2, 1, 1, 1, 1]]

  #equality testing
  g1 = ZZLocalGenus(2,[[0, 2, 7, 0, 0], [3, 1, 7, 1, 7]])
  g2 = ZZLocalGenus(2,[[0, 2, 3, 0, 0], [3, 1, 3, 1, 3]])
  @test g1 != g2

  g1 = genus_from_gram(A, 3)
  g2 = genus_from_gram(A, 3)
  @test g1 == g2
  @test iseven(g1)
  @test 4==dim(g1)
  @test 4 == rank(g1)
  @test 4 == dim(g1)
  @test 6 == det(g1)
  g1 = genus_from_gram(A,2)
  @test det(g1) == 3*8

  A = diagonal_matrix(map(ZZ,[1,3,-3]))
  @test excess(genus_from_gram(A, 2)) == 2
  @test excess(genus_from_gram(A, 3)) == 0
  @test excess(genus_from_gram(A, 5)) == 0
  @test excess(genus_from_gram(A, 7)) == 0
  @test excess(genus_from_gram(A, 11)) == 0
  A = 2*diagonal_matrix(map(ZZ,[1,3,-3]))
  @test excess(genus_from_gram(A, 2)) == 2
  @test excess(genus_from_gram(A, 3)) == 0
  @test excess(genus_from_gram(A, 5)) == 0
  @test excess(genus_from_gram(A, 7)) == 0
  @test excess(genus_from_gram(A, 11)) == 0

  A = 2*diagonal_matrix(map(ZZ,[1,2,3,4]))
  @test excess(genus_from_gram(A, 2)) == 2
  @test excess(genus_from_gram(A, 3)) == 6
  @test excess(genus_from_gram(A, 5)) == 0
  @test excess(genus_from_gram(A, 7)) == 0
  @test excess(genus_from_gram(A, 11)) == 0

  A = diagonal_matrix(map(ZZ,[2, 4, 18]))
  G = genus_from_gram(A, 2)
  @test level(G) == 4

  A = diagonal_matrix(map(ZZ,[2, 4, 18]))
  G = genus_from_gram(A, 2)
  @test norm(G) == 2
  @test scale(G) == 2
  @test scale(genus_from_gram(A, 3)) == 1
  A = ZZ[0 1; 1 0]
  @test norm(genus_from_gram(A, 2)) == 2

  A = diagonal_matrix(map(ZZ, [1, 2, 3]))
  g = genus_from_gram(A, 2)
  @test signature(g) == 5
  g = genus_from_gram(A, 3)
  @test signature(g) == 1

  A = matrix(ZZ, 2, 2, [1,1,1,2])
  G2 = genus_from_gram(A, 2)
  @test Hecke._is2adic_genus(G2._symbol)
  @test Hecke._is2adic_genus(G2)
  @test sprint(show, G2) isa String
  A = matrix(ZZ, 2, 2, [1,0,0,2])
  G = genus_from_gram(A)
  @test 2 == det(G)
  @test !iseven(G)
  @test G != rescale(G, -1)

  output =[[15, 2, 3, 0, 0],
         [15, 2, 7, 0, 0],
         [15, 2, 1, 1, 2],
         [15, 2, 5, 1, 6],
         [15, 2, 1, 1, 6],
         [15, 2, 5, 1, 2],
         [15, 2, 7, 1, 0],
         [15, 2, 3, 1, 4]]
  @test output == Hecke._blocks([15, 2, 0, 0, 0])

  @test length(Hecke._local_genera(2, 3, 1, 0, 2, false))[1]==12
  @test length(Hecke._local_genera(2, 3, 1, 0, 2, true))[1]==4
  @test length(Hecke._local_genera(5, 2, 2, 0, 2, true))[1]==6

  @test length(integer_genera((2,2), 10, even=true))==0  # check that a bug in catesian_product_iterator is fixed
  @test 4 == length(integer_genera((4,0), 125, even=true))
  G = genus_from_gram(diagonal_matrix(map(ZZ,[2, 4, 18])))
  @test 36 == level(G)
  G = genus_from_gram(diagonal_matrix(map(ZZ,[2, 4, 18])))
  @test 2 == scale(G)
  @test 2 == norm(G)

  G = genus_from_gram(diagonal_matrix(map(ZZ,[6, 4, 18])))
  @test norm(G) == 2
  @test sprint(show, G) isa String
  G = genus_from_gram(matrix(ZZ, 2, 2, [0, 1, 1, 0]))
  @test norm(G) == 2


  @test all(hasse_invariant(g) == hasse_invariant(ambient_space(representative(g)),prime(g)) for g in Hecke._local_genera(2,3,1,0,2,false))
  @test all(hasse_invariant(g) == hasse_invariant(ambient_space(representative(g)),prime(g)) for g in Hecke._local_genera(2,5,4,0,4,true))
  @test all(hasse_invariant(g) == hasse_invariant(ambient_space(representative(g)),prime(g)) for g in Hecke._local_genera(3,2,2,0,2,true))
  @test all(hasse_invariant(g) == hasse_invariant(ambient_space(representative(g)),prime(g)) for g in Hecke._local_genera(3,3,4,0,4,true))
  @test all(hasse_invariant(g) == hasse_invariant(ambient_space(representative(g)),prime(g)) for g in Hecke._local_genera(5,2,2,0,2,true))

  A = diagonal_matrix(ZZRingElem[2, -4, 6, 8])
  G = genus_from_gram(A)
  q1 = discriminant_group(G)
  q2 = discriminant_group(integer_lattice(gram=A))

  A = matrix(ZZ, 0, 0, [])
  g2 = genus_from_gram(A, 2)
  g3 = genus_from_gram(A, 3)
  g = genus_from_gram(A)
  @test norm(g) == 0
  @test scale(g) == 0
  @test det(g) == 1
  @test rank(g) == 0
  @test level(g) == 1
  @test iseven(g)
  @test signature(g) == 0
  @test rank(representative(g))==0
  @test norm(g2) == 0
  @test scale(g2) == 0
  @test det(g2) == 1
  @test rank(g2) == 0
  @test iseven(g2)
  @test level(g2) == 1
  @test signature(g2) == 0
  @test excess(g2) == 0
  @test norm(g3) == 0
  @test scale(g3) == 0
  @test det(g3) == 1
  @test rank(g3) == 0
  @test signature(g3) == 0
  @test excess(g3) == 0
  @test rank(representative(g2))==0


  g3 = genus_from_gram(diagonal_matrix(map(ZZ,[1,3,27])), 3)
  n3 = genus_from_gram(matrix(ZZ,0,0,[]),3)
  n5 = genus_from_gram(matrix(ZZ,0,0,[]),5)
  @test g3 == direct_sum(n3, g3)
  @test_throws ArgumentError direct_sum(n3, n5)
  @test n3 == direct_sum(n3, n3)
  @test Hecke._species_list(g3) == [1, 1, 1]
  h3 = genus_from_gram(diagonal_matrix(map(ZZ,[1,3,9])), 3)
  @test Hecke._standard_mass(h3) ==  9//16
  @test direct_sum(g3,h3)==direct_sum(h3,g3)

  @test Hecke.is_direct_summand_with_data(g3,g3)[1]

  for g in integer_genera((1,3),120)
    for h in integer_genera((2,2),40)
      gh = g+h
      @test g in gh - h
      @test h in gh - g
      @test all(gh == i + h for i in gh-h)
    end
  end




  # These examples are taken from Table 2 of [CS1988]_::

  M_p = Hecke._M_p
  @test M_p(0, 2) == 1
  @test M_p(1, 2) == 1//2
  @test M_p(-2, 2) == 1//3
  @test M_p(2, 2) == 1
  @test M_p(3, 2) == 2//3
  @test M_p(-4, 2) == 8//15
  @test M_p(4, 2) == 8//9
  @test M_p(5, 2) == 32//45
  @test M_p(0, 3) == 1
  @test M_p(1, 3) == 1//2
  @test M_p(-2, 3) == 3//8
  @test M_p(2, 3) == 3//4
  @test M_p(3, 3) == 9//16
  @test M_p(-4, 3) == 81//160
  @test M_p(4, 3) == 81//128
  @test M_p(5, 3) == 729//1280
  @test M_p(0, 5) == 1
  @test M_p(1, 5) == 1//2
  @test M_p(-2, 5) == 5//12
  @test M_p(2, 5) == 5//8
  @test M_p(3, 5) == 25//48
  @test M_p(-4, 5) == 625//1248
  @test M_p(4, 5) == 625//1152

  A = diagonal_matrix(ZZRingElem[1, 1, 1, 1])
  G = genus_from_gram(A)
  @test Hecke._standard_mass_squared(G) == (1//48)^2

  @test Hecke._quadratic_L_function_squared(1, -4) == (1//4)^2
  @test Hecke._quadratic_L_function_squared(-4, -4) == (5//2)^2
  @test Hecke._quadratic_L_function_squared(2, 1) == (1//6)^2

  @test Hecke._zeta_exact(4)==1//90
  @test Hecke._zeta_exact(-3)==1//120
  @test Hecke._zeta_exact(0)==-1//2


  @test Hecke._gamma_exact(4)==6
  @test Hecke._gamma_exact(3)==2
  @test Hecke._gamma_exact(2)==1
  @test Hecke._gamma_exact(1)==1

  @test Hecke._gamma_exact(1//2)==1
  @test Hecke._gamma_exact(3//2)==1//2
  @test Hecke._gamma_exact(5//2)==3//4
  @test Hecke._gamma_exact(7//2)==15//8

  @test Hecke._gamma_exact(-1//2)==-2
  @test Hecke._gamma_exact(-3//2)==4//3
  @test Hecke._gamma_exact(-5//2)==-8//15
  @test Hecke._gamma_exact(-7//2)==16//105


  A = matrix(ZZ, 2, 2, [1, 1, 1, 2])
  G = genus_from_gram(A)
  @test Hecke._isglobal_genus(G)
  G = genus_from_gram(diagonal_matrix(ZZRingElem[2, 2, 2, 2]))
  G._symbols[1]._symbol=[[0,2,3,0,0], [1,2,5,1,0]]
  @test !Hecke._isglobal_genus(G)


  L = integer_lattice(gram=matrix(ZZ, 2, 2, [0, 1, 1, 0]))
  G = genus(L)
  g2 = genus(L, 2)
  g7 = genus(L, 7)
  @test local_symbol(G, 2) == g2
  @test local_symbol(G, 7) == g7
  q = discriminant_group(G) # corner case
  @test order(q) == 1
  L2 = integer_lattice(gram=2*ZZ[2 1; 1 2])
  G2 = genus(L2)
  @test genus(direct_sum(L,L2)[1]) == direct_sum(G, G2)
  @test length(representatives(G2)) == 1
  @test representative(G2)===representative(G2) # caching

  G = integer_genera((8,0), 1, even=true)[1]
  @test mass(G) == 1//696729600

  G = genus_from_gram(diagonal_matrix(ZZRingElem[1, 3, 9]),3)
  @test Hecke._mass_squared(G) == (9//8)^2

  # representatives, mass and genus enumeration
  DB = lattice_database()
  for i in 1:(long_test ? 200 : 10)
    L = lattice(DB,i)
    G = genus(L)
    q1 = quadratic_space(G)
    q2 = rational_span(L)
    @test Hecke.is_isometric(q1, q2)
    L2 = representative(G)
    G2 = genus(L2)
    @test G==G2
  end

  genus_orders_sage = [[1, 1], [1], [1, 1], [1, 1, 1, 1], [1, 1], [1, 1], [1, 1], [1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 2, 2], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 2], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 2], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 2, 2, 2, 2], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [2, 2], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 2], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1], [1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 2], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 3, 3, 3, 3], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 2, 2, 2], [1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 2, 2], [2, 2], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 2, 2], [1, 2], [1, 1, 1, 1, 1, 1], [1, 2, 2, 2], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 2, 2], [1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 3, 3, 4, 4], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 2], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1], [1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1], [1, 2], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2], [1, 1, 1, 1, 1, 1], [1, 1]]

  for d in 1:(long_test ? 199 : 50)
    L = [length(representatives(G)) for G in integer_genera((1,1), d)]
    @test genus_orders_sage[d] == sort!(L)
  end


  # some randomly chosen unimodular matrices
  B = [ZZ[7 -4; 2 -1],
  matrix(ZZ,3,3,[1, 1, -4, 0, 1, -3, 0, -1, 4]),
  matrix(ZZ,4,4, [0, -4, -3, -1, 1, -2, -3, -1, -1, -1, 1, 0, 1, -2, -4, 1])]

  sigdet = []
  for d  in 1:(long_test ? 32 : 10)
    for sig in [(2,0), (1,1), (1,2),(4,0)]
      push!(sigdet, (sig, d))
    end
  end

  if long_test
    for sig in [(0,3), (1,2), (2,2)]
      push!(sigdet, (sig, 2^7))
    end
  end

  for (sig,d) in sigdet
    for G in integer_genera(sig, d)
      L = representative(G)
      spL = ambient_space(L)
      b = B[rank(L)-1]
      spLt = quadratic_space(QQ, b*gram_matrix(L)*transpose(b))
      # Our is_isometric_with_isometry is too slow to handle the other cases
      if rank(L) <= 2
        flag, iso = Hecke.is_isometric_with_isometry(spL,spLt)
        @test flag
        @test iso*gram_matrix(spLt)*transpose(iso) == gram_matrix(spL)
      end
      if is_definite(L)
        # compare the two algorithms used to calculate the mass
        @test mass(L) == mass(G)
      end
      @test genus(L)==G
      D = discriminant_group(L)
      q1, _ = normal_form(D)
      q1 = Hecke.gram_matrix_quadratic(q1)
      q2 = discriminant_group(G)
      q2, _ = normal_form(q2)
      q2 = Hecke.gram_matrix_quadratic(q2)
      @test q1 == q2
      G2 = genus(D, sig)
      if iseven(G) == true
        @test is_genus(D, sig) == true
      end
      @test G == G2
      # test local representations
      if rank(L) >= 2
        diag = diagonal_matrix(QQFieldElem[1, 2])*basis_matrix(L)[1:2,:]
        subL = lattice(ambient_space(L), diag)
        if iszero(signature_tuple(subL)[2])
          g = genus(subL)
          @test represents(G, g)
        end
      end
      if rank(L) >= 3
        diag = diagonal_matrix(QQFieldElem[1, 2, 4])*basis_matrix(L)[1:3,1:end]
        subL = lattice(ambient_space(L), diag)
        g = genus(subL)
        @test represents(G, g)

        diag = diagonal_matrix(QQFieldElem[4, 2, 2])*basis_matrix(L)[1:3,1:end]
        subL = lattice(ambient_space(L), diag)
        g = genus(subL)
        @test represents(G, g)
      end
    end
  end

  for d in 1:(long_test ? 50 : 10)
    for sig in [(2,0),(3,0),(4,0)]
      for G in integer_genera(sig,d)
        m = mass(G)
        L = representative(G)
        @test genus(L)==G
        @test mass(L)==m
        rep = genus_representatives(L)
        @test sum(1//automorphism_group_order(M) for M in rep)==m
         q = ambient_space(L)
         for r in rep
           qr = ambient_space(r)
           #b, i = Hecke.is_isometric_with_isometry(q,qr)
           @test is_isometric(q, qr)
           #@test b
           #@test i*gram_matrix(qr)*transpose(i) == gram_matrix(q)
         end
      end
    end
  end


  # primes
  G = genus(root_lattice(:E, 7))
  lis = @inferred primes(G)
  @test lis == ZZRingElem[2]

  G = genus(hyperbolic_plane_lattice(2*3*5*7*37))
  lis = @inferred primes(G)
  @test lis == ZZRingElem[2,3,5,7,37]

  # primary and elementary

  L = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  Lr = root_sublattice(L) #this is D4
  Ls = orthogonal_submodule(L, Lr)
  G = genus(L)
  Gr = genus(Lr)
  Gs = genus(Ls)
  @test !is_primary_with_prime(G)[1]
  @test is_elementary(Gr, 2)
  bool, p = @inferred is_primary_with_prime(Gs)
  @test bool && !is_elementary(Gs, p)

  for i in [6,7,8]
    L = root_lattice(:E, i)
    G = genus(L)
    @test is_elementary(G, 9-i)
    @test i != 8 || is_unimodular(G)
  end
  G = [genus(root_lattice(:D, j)) for j in [4,5,6,7]]
  @test all(g -> is_primary(g, 2), G)
  @test all(!is_unimodular, G)
  j = any(g -> !is_elementary(g,2), G)
  @test j !== nothing

end

@testset "spinor genus" begin
  # The following examples are given in
  # [CS99] 3rd edition, Chapter 15, 9.6 pp. 392

  A = diagonal_matrix(QQFieldElem[3, 16])
  G = genus_from_gram(A)
  sym2 = local_symbols(G)[1]
  @test automorphous_numbers(sym2) == [3, 5]

  A = integer_lattice(gram=ZZ[2 1 0; 1 2 0; 0 0 18])
  G = genus(A)
  sym = local_symbols(G)
  @test automorphous_numbers(sym[1]) == [1, 3, 5, 7]
  @test automorphous_numbers(sym[2]) == [1, 3]

  # Note that the generating set given is not minimal.
  # The first supplementation rule is used here::

  A = diagonal_matrix(QQFieldElem[2, 2, 4])
  G = genus_from_gram(A)
  sym = local_symbols(G)
  @test automorphous_numbers(sym[1]) == [1, 2, 3, 5, 7]

  # but not there::

  A = diagonal_matrix(QQFieldElem[2, 2, 32])
  G = genus_from_gram(A)
  sym = local_symbols(G)
  @test automorphous_numbers(sym[1]) == [1, 2, 5]

  # Here the second supplementation rule is used::

  A = diagonal_matrix(QQFieldElem[2, 2, 64])
  G = genus_from_gram(A)
  sym = local_symbols(G)
  @test automorphous_numbers(sym[1]) == [1, 2, 5]

  L1 = integer_lattice(gram=ZZ[6 3 0; 3 6 0; 0 0 2])
  g = genus(L1)
  # two classes in the improper spinor genus
  @test length(Hecke.proper_spinor_generators(g))==1
  @test !is_automorphous(g, 5)

  M1 = matrix(ZZ, 4, 4, [3,0,-1,1,0,3,-1,-1,-1,-1,6,0,1,-1,0,6])
  L1 = integer_lattice(gram=M1)
  g = genus(L1)
  @test Hecke.proper_spinor_generators(g) == [3]
  @test Hecke.improper_spinor_generators(g) == [] # unique in genus


 L = [ZZ[1 0 0 0; 0 32 0 4; 0 0 16 0; 0 4 0 1],
  ZZ[16 0 8 12; 0 32 24 20; 8 24 23 21; 12 20 21 22],
  ZZ[36 18 33 3; 18 36 39 24; 33 39 50 22; 3 24 22 20],
  ZZ[4 2 3 1; 2 4 3 2; 3 3 12 6; 1 2 6 10],
  ZZ[1 0 0 0; 0 128 0 8; 0 0 16 0; 0 8 0 1],
  ZZ[64 0 32 0; 0 2 0 1; 32 0 32 0; 0 1 0 1],
  ZZ[64 32 48 40; 32 48 32 40; 48 32 39 35; 40 40 35 38],
  ZZ[16 12 0 0; 12 11 0 0; 0 0 16 4; 0 0 4 3]]
 L = [integer_lattice(gram=g) for g in L]
 G = [genus(i) for i in L]
 @test [length(Hecke.proper_spinor_generators(i)) == length(Hecke.improper_spinor_generators(i)) for i in G] == [1,0,1,0,1,1,0,0]

end

@testset "non integral genera" begin
  # Rescaling
  L = root_lattice(:D, 7)
  G = genus(L)
  G2 = @inferred rescale(G, -2)
  @test genus(rescale(L, -2)) == G2
  @test signature_pair(G2) == reverse(signature_pair(G))
  @test det(G2) == (-2)^7*det(G)
  @test scale(G2) == 2*scale(G)
  @test rescale(G2, -1//2) == G
  G3 = @inferred rescale(G2, 3//5)
  @test scale(G3) == 6//5
  @test rescale(G3, -5//6) == G
  @test_throws ArgumentError rescale(G, ZZ(0))
  @test_throws ArgumentError rescale(G, QQ(0))

  # Printing
  G = genus(rescale(root_lattice(:E, 8), 1//(2*3*5*7*11*13*17)))
  @test sprint(show, G) isa String

  # Representative
  L = hyperbolic_plane_lattice(4)
  G = genus(L)
  G2 = rescale(G, -1//15)
  L2 = representative(G2)
  @test genus(L2) == G2
  @test G2 == genus(hyperbolic_plane_lattice(-4//15))
  @test genus(rescale(L2, -15)) == G
  L = root_lattice(:A, 4)
  G = genus(L)
  G2 = rescale(G, -1//13)
  G22 = direct_sum(G2, G)
  L2 = representative(G22)
  @test genus(L2) == G22
  G = integer_genera((0,8), 1)[1]
  G2 = rescale(G, -5)
  G3 = rescale(G, 7//92)
  G4 = rescale(G, -1//10000009)
  L = representative(G)
  @test genus(rescale(L, -5)) == G2
  @test genus(rescale(L, 7//92)) == G3
  @test genus(rescale(L, -1//10000009)) == G4

  # Representatives
  L = root_lattice(:A, 8)
  L2 = rescale(L, -1//8)
  repL = genus_representatives(L)
  repL2 = genus_representatives(L2)
  @test all(LL -> genus(LL) == genus(L2), repL2)
  @test length(repL) == length(repL2) == 2
  @test all(LL -> genus(rescale(LL, -8)) == genus(L), repL2)
  @test !is_isometric(repL2[1], repL2[2])

  # Enumeration
  gen = @inferred integer_genera((1, 1), 4//3, min_scale = 1//18, max_scale = 12)
  @test length(gen) == 8
  @test all(g -> det(g) == -4//3, gen)
  @test all(!is_integral, gen)
  @test all(g -> scale(g) in [1//9, 1//3, 2//9, 2//3], gen)
  gen = @inferred integer_genera((1, 1), 4//3, min_scale = 1//18, max_scale = 12, even = true)
  @test isempty(gen)
  @test_throws ArgumentError integer_genera((1,1), 4//3, min_scale = -1//18)
  @test_throws ArgumentError integer_genera((1,1), 4//3, max_scale = -12)
  gen1 = @inferred integer_genera((0,8), 5, even = true)
  @test length(gen1) == 1
  gen2 = @inferred integer_genera((0, 8), 5, min_scale = 1//5, even = true)
  @test length(gen2) == 7
  gen3 = integer_genera((0,8), 5)
  gen4 = integer_genera((0, 8), 5, min_scale = 1//5)
  @test all(g -> g in gen4, gen3)
  @test all(g -> g in gen4, gen2)
  @test isempty(integer_genera((0, 8), 1, min_scale = 2))
  gen = @inferred integer_genera((0,8), 1, min_scale = 1//2, max_scale = 4)
  @test length(gen) == 69
  gen = @inferred integer_genera((0,8), 2^8, min_scale = 1, max_scale = 8)
  @test length(gen) == 69
  @test !isempty(integer_genera((4,0), 5; min_scale=1, max_scale=15, even=true))

  # Mass
  gen = integer_genera((0,8), 16, even=true)
  for g in gen
    k = rand(-50:50)
    while k == 0
      k = rand(-50:50)
    end
    g2 = rescale(g, 1//k)
    @test mass(g) == mass(g2)
  end

  # Discriminant group
  G = genus(rescale(root_lattice(:A, 1), 1//3))
  @test_throws ArgumentError discriminant_group(G)

  # Represents
  for k in 1:10
    n = rand(4:50)
    S = rand([:A, :D])
    L = root_lattice(S, n)
    G = genus(L)
    G2 = genus(dual(L))
    @test represents(G2, G)
    @test !represents(G, G2)
  end

  # Spinor genera
  M1 = matrix(ZZ, 4, 4, [3,0,-1,1,0,3,-1,-1,-1,-1,6,0,1,-1,0,6])
  L = integer_lattice(gram = M1)
  G = genus(L)
  G2 = rescale(G, 8//109)
  @test_throws ArgumentError Hecke.automorphous_numbers(local_symbol(G2, 109))
  @test_throws ArgumentError Hecke.is_automorphous(G2, 6)
  @test Hecke.improper_spinor_generators(G) == Hecke.improper_spinor_generators(G2)
  @test Hecke.proper_spinor_generators(G) == Hecke.proper_spinor_generators(G2)

  # Class number
  let
    L = root_lattice(:E, 8)
    @test class_number(genus(L)) == 1
  end

  # zero lattice
  let
    G = genus(integer_lattice(ZZ[;]))
    @test mass(G) == 1
    @test length(representatives(G)) == 1
  end
end

@testset "Fix issues" begin
  ## Issue 1103
  @test sprint(show, "text/plain", genus(root_lattice(:E, 8), 2)) isa String

  # embed_in_unimodular with ZZRingElem signature agrees with the Int version
  S = root_lattice(:A, 2)
  L1, S1, = embed_in_unimodular(S, ZZ(8), ZZ(0))
  L2, S2, = embed_in_unimodular(S, 8, 0)
  @test gram_matrix(L1) == gram_matrix(L2)
  @test basis_matrix(S1) == basis_matrix(S2)
  @test genus(L1) == genus(root_lattice(:E, 8))
  @test is_primitive(L1, S1)
end

@testset "Canonical symbols" begin
  # From Allcock, Gal, Mark "The Conway--Sloane calculus for 2-adic lattices"
  sym = Vector{Int}[[0,2,1,0,0], [1,2,3,1,4], [2,3,1,1,7], [4,1,1,1,1], [5,2,1,0,0], [6,2,3,0,0], [7,1,1,1,7], [8,1,1,1,1], [9,4,3,0,0]]
  @test Hecke._canonical_2adic_symbol(sym) == "{1}^{-2}_{II}[{2}^{2}{4}^{3}]_{7}{16}^{1}_{1}{32}^{2}_{II}{64}^{-2}_{II}[{128}^{1}{256}^{-1}]_{4}{512}^{4}_{II}"

  # From Conway--Sloane's book
  sym = Vector{Int}[[0, 2, 1, 0, 0], [1,2,3,1,6], [2,3,1,1,5],[4,1,1,1,1],[5,2,1,0,0],[6,2,3,0,0],[7,4,3,0,0],[8,1,3,1,3]]
  @test Hecke._canonical_2adic_symbol(sym) == "{1}^{-2}_{II}[{2}^{2}{4}^{3}]_{7}{16}^{1}_{1}{32}^{2}_{II}{64}^{-2}_{II}{128}^{4}_{II}{256}^{1}_{7}"

  sym1 = [[0, 2, 1, 0, 0], [1,2,3,1,1],[2,3,1,1,2],[4,1,1,1,1],[5,2,1,0,0]];
  sym2 = [[0, 2, 1, 0, 0], [1,2,1,1,1],[2,3,1,1,2],[4,1,3,1,5],[5,2,1,0,0]];
  sym3 = [[0, 2, 1, 0, 0], [1,2,1,1,1],[2,3,3,1,6],[4,1,1,1,1],[5,2,1,0,0]];
  @test Hecke._canonical_2adic_symbol(sym1) == Hecke._canonical_2adic_symbol(sym2) == Hecke._canonical_2adic_symbol(sym3)

  # Completeness tests
  @test length(Hecke._local_genera(ZZ(2), 8, 10, 0, 6, false)) == 2612
  l1 = Hecke._local_genera(ZZ(2), 4, 5, -2, 4, false)
  @test length(l1) == 752

  @test length(integer_genera((2,7), 192)) == 116
  l2 = integer_genera((2,7), 192; min_scale = 1//15)
  @test length(l2) == 928

  # Run old code to see that nothing breaks
  test1 = [hash(g, zero(UInt); use_canonical_symbol=false) for g in l1]
  test2 = [hash(G, zero(UInt); use_canonical_symbol=false) for G in l2]
  @test all(g -> count(g2 -> ==(g, g2; use_canonical_symbol=false), l1) == 1, l1)
  @test all(g -> count(g2 -> ==(g, g2; use_canonical_symbol=false), l2) == 1, l2)
end

@testset "Fix enumeration odd indefinite lattice of rank 3" begin
  s = Vector{Int}[[ 1, 0, 0, 0, -12, -102, 0, -102, -3 ],
                  [ -2, 4, -2, 4, 67, -17, -2, -17, 73 ],
                  [ -12, 6, 0, 6, 22, -6, 0, -6, 36 ],
                  [ 1, 6, -3, 6, -12, 6, -3, 6, 222 ],
                  [ 13, 5, 7, 5, 13, -25, 7, -25, -2 ],
                  [ -1, 7, 0, 7, -1, 0, 0, 0, 27 ],
                  [ 1, 0, 0, 0, -12, 6, 0, 6, 213 ],
                  [ -2, 1, 17, 1, 13, 5, 17, 5, 13 ],
                  [ 1, 15, 6, 15, 6, -9, 6, -9, 9 ],
                  [ -4, 14, 0, 14, -1, 0, 0, 0, 27 ],
                  [ -1, 7, 0, 7, -1, 0, 0, 0, 108 ],
                  [ 8, 0, -14, 0, 18, -9, -14, -9, -25 ],
                  [ -1, -8, 13, -8, 11, 11, 13, 11, 50 ]]

  for m in s
    L = integer_lattice(; gram=matrix(QQ, 3, 3, m))
    @test length(genus_representatives(L)) == 2
  end
end

@testset "Fix improper spinor genera enumeration for special indefinite genera" begin
  P = ZZ(17 * 89)
  L = integer_lattice(; gram=diagonal_matrix(QQ, QQ.([1, -P^2, P^4])))
  R = genus_representatives(L)
  @test length(R) == 4
  classes = Int[]
  for i in eachindex(R)
    isnothing(findfirst(j -> is_isometric(R[i], R[j]), classes)) && push!(classes, i)
  end
  @test length(classes) == 4

  P = ZZ(17 * 89 * 409)
  L = integer_lattice(; gram=diagonal_matrix(QQ, QQ.([1, -P^2, P^4])))
  R = genus_representatives(L)
  @test length(R) == 8
  classes = Int[]
  for i in eachindex(R)
    isnothing(findfirst(j -> is_isometric(R[j], R[i]), classes)) && push!(classes, i)
  end
  @test length(classes) == 8
end

@testset "Direct summands of genera" begin
  # g1 - g2 lists the genera g3 with g2 + g3 == g1
  dg(v) = integer_lattice(; gram = diagonal_matrix(QQ, v))
  g(v) = genus(dg(v))
  z = genus(integer_lattice(; gram = zero_matrix(QQ, 0, 0)))
  vs = [[1], [2], [3], [1, 1], [1, 2], [1, 3], [2, 3], [1, 9], [3, 9],
        [2, 6], [1, 4], [1, 1, 3], [1, 2, 4], [1, 3, 9], [1, 2, 3]]
  for v in vs, w in vs
    length(w) < length(v) || continue
    G1 = g(v)
    G2 = g(w)
    @test all(G3 -> G2 + G3 == G1, G1 - G2)
    for p in [2, 3]
      a = local_symbol(G1, p)
      b = local_symbol(G2, p)
      @test all(c -> b + c == a, a - b)
    end
  end
  for v in vs, w in vs
    G1 = g(v)
    G2 = g(w)
    @test G1 in (G1 + G2) - G2
    for p in [2, 3]
      a = local_symbol(G1, p)
      b = local_symbol(G2, p)
      @test a in (a + b) - b
    end
  end
  # regression tests at odd primes
  s(v) = local_symbol(g(v), 3)
  @test isempty(s([1, 9]) - s([3]))
  @test isempty(s([3, 9]) - s([1]))
  @test isempty(s([1, 3]) - s([2]))
  @test isempty(s([1, 1]) - s([3]))
  @test isempty(g([3, 9]) - g([1]))
  @test s([1, 3, 9]) - s([3]) == [s([1, 9])]
  # rank zero
  for p in [2, 3]
    a = local_symbol(g([1, p]), p)
    zp = local_symbol(z, p)
    @test rank(zp) == 0
    @test direct_sum(a, zp) == a
    @test direct_sum(zp, a) == a
    @test a - zp == [a]
    @test a - a == [zp]
    @test isempty(a - (a + a))
  end
end

@testset "Printing of genera and local genera" begin
  # detailed, terse and latex printing, canonical symbols without unit part
  dg(v) = integer_lattice(; gram = diagonal_matrix(QQ, v))
  g(v) = genus(dg(v))
  z = genus(integer_lattice(; gram = zero_matrix(QQ, 0, 0)))
  G = g([1, 3])
  @test sprint(show, MIME"text/plain"(), G) ==
        """
        Genus symbol for integer lattices
        Signatures: (2, 0, 0)
        Local symbols:
          Local genus symbol at 2: 1^-2_4
          Local genus symbol at 3: 1^1 3^1"""
  @test sprint(show, MIME"text/plain"(), g([1, 1])) ==
        """
        Genus symbol for integer lattices
        Signatures: (2, 0, 0)
        Local symbol:
          Local genus symbol at 2: 1^2_2"""
  s2 = local_symbol(g([1, 2]), 2)
  s3 = local_symbol(G, 3)
  @test sprint(show, MIME"text/plain"(), s2) ==
        """
        Local genus symbol for integer lattices
        Prime: 2
        Jordan blocks (val, rank, det, sign, oddity):
          (0, 1, 1, 1, 1)
          (1, 1, 1, 1, 1)"""
  @test sprint(show, MIME"text/plain"(), s3) ==
        """
        Local genus symbol for integer lattices
        Prime: 3
        Jordan blocks (val, rank, det):
          (0, 1, 1)
          (1, 1, 1)"""
  @test sprint(show, MIME"text/plain"(), local_symbol(g([1]), 3)) ==
        """
        Local genus symbol for integer lattices
        Prime: 3
        Jordan block (val, rank, det):
          (0, 1, 1)"""
  z2 = local_symbol(z, 2)
  @test sprint(show, MIME"text/plain"(), z2) ==
        """
        Local genus symbol for integer lattices
        Prime: 2
        Jordan block (val, rank, det, sign, oddity):"""
  @test sprint(show, s3) == "Local genus symbol at 3: 1^1 3^1"
  @test sprint(show, z2; context = :supercompact => true) ==
        "Empty local integer genus"
  @test sprint(show, s2; context = :supercompact => true) ==
        "2: (0, 1, 1, 1, 1)(1, 1, 1, 1, 1)"
  @test sprint(show, s3; context = :supercompact => true) ==
        "3: (0, 1, 1)(1, 1, 1)"

  @test sprint(show, MIME"text/latex"(), g([1, 2, 3])) ==
        "\\(\\mathrm{I}_{(3, 0)}2^{1}_{1}3^{1}\\)"
  @test sprint(show, MIME"text/latex"(), genus(root_lattice(:E, 8))) ==
        "\\(\\mathrm{II}_{(8, 0)}\\)"
  H = genus(rescale(dg([1, 2, 3, 9]), 1//6))
  @test sprint(show, MIME"text/latex"(), H) ==
        "\\(\\mathrm{I}_{(4, 0)}(1/2)^{3}_{7}(1/3)^{-2}3^{-1}\\)"

  t = local_symbol(g([1, 3, 9]), 3)
  @test canonical_symbol(t) == "{1}^{1}{3}^{1}{9}^{1}"
  @test canonical_symbol(t; odd_ones = false) == "{3}^{1}{9}^{1}"
  t = local_symbol(genus(rescale(dg([1, 3, 9]), 1//3)), 3)
  @test canonical_symbol(t; odd_ones = false) == "{1/3}^{1}{3}^{1}"
end

@testset "Invariants of local genera in corner cases" begin
  # missing scales, negative scales, discriminant groups, cached data
  dg(v) = integer_lattice(; gram = diagonal_matrix(QQ, v))
  g(v) = genus(dg(v))
  z = genus(integer_lattice(; gram = zero_matrix(QQ, 0, 0)))
  s2 = local_symbol(g([1, 2]), 2)
  s3 = local_symbol(g([1, 3]), 3)
  @test symbol(s3, 1) == [1, 1, 1]
  @test symbol(s3, 5) == [5, 0, 1]
  @test symbol(s2, 5) == [5, 0, 1, 0, 0]

  # the p-excess is invariant under rescaling by squares
  L = dg([1, 1, 9])
  @test excess(local_symbol(genus(rescale(L, 1//9)), 3)) ==
        excess(local_symbol(genus(L), 3))
  @test excess(local_symbol(genus(rescale(dg([1, 3, 9]), 1//3)), 3)) == 4

  @test !(==(g([1, 3]), g([-1, 3]); use_canonical_symbol = false))
  @test ==(g([1, 3]), g([1, 3]); use_canonical_symbol = false)

  for v in [[2, 6], [2, 2], [2, 4, 18], [1, 2, 4, 4]], p in [2, 3]
    L = dg(v)
    is_even(L) || p == 2 || continue
    T = discriminant_group(local_symbol(genus(L), p))
    P, = primary_part(discriminant_group(L), p)
    @test is_isometric_with_isometry(T, P)[1]
  end
  for p in [2, 3]
    @test order(discriminant_group(local_symbol(z, p))) == 1
    @test order(discriminant_group(local_symbol(g([1, 1]), p))) == 1
  end
  t = local_symbol(genus(rescale(dg([1, 3]), 1//3)), 3)
  @test_throws ArgumentError discriminant_group(t)

  G = g([1, 1, 3])
  @test representatives(G) === representatives(G)
  @test is_automorphous(G, 5)
  @test_throws ErrorException is_automorphous(G, 3)

  # the isometry group of a lattice of rank one has order two
  @test mass(g([5])) == 1//2
  @test mass(g([-5])) == 1//2
  @test mass(genus(rescale(dg([5]), 1//3))) == 1//2
end

@testset "Embeddings into unimodular genera" begin
  # embed is only available for unimodular genera
  E8 = root_lattice(:E, 8)
  A2 = root_lattice(:A, 2)
  L, S, i = embed(A2, genus(E8))
  @test genus(L) == genus(E8)
  @test genus(S) == genus(A2)
  @test is_sublattice(L, S)
  @test is_primitive(L, S)
  dg(v) = integer_lattice(; gram = diagonal_matrix(QQ, v))
  @test_throws ErrorException embed(A2, genus(dg([1, 1, 3])))
  @test_throws ArgumentError embed(rescale(A2, 1//2), genus(E8))
end

@testset "Enumeration of definite genera by neighbours" begin
  # variants of enumerate_definite_genus, verified with the mass formula
  dg(v) = integer_lattice(; gram = diagonal_matrix(QQ, v))
  function is_complete(r)
    all(M -> genus(M) == genus(r[1]), r) || return false
    any(is_isometric(r[i], r[j]) for i in 1:length(r) for j in 1:(i - 1)) &&
      return false
    return sum(1//automorphism_group_order(M) for M in r) == mass(r[1])
  end
  half_gram(M) = "[" * join([string(gram_matrix(M)[i, j])
                             for i in 1:rank(M) for j in i:rank(M)], ",") * "]"
  saved(d) = Set(readlines(joinpath(d, f))[2] for f in readdir(d))

  # 3 is not a Kneser prime for the first two genera, but for the third one
  for v in [[1, 3, 3, 3], [1, 3, 6], [1, 1, 1, 3, 3]]
    r, m = enumerate_definite_genus([dg(v)])
    @test is_zero(m)
    @test is_complete(r)
  end

  # a genus with two spinor genera
  L = integer_lattice(; gram = QQ[2 1 0; 1 2 0; 0 0 18])
  Lh = rescale(L, 1//2)
  for M in [L, Lh]
    mktempdir() do d
      r = enumerate_definite_genus(M; save_partial = true, save_path = d)
      @test length(r) == 2
      @test is_complete(r)
      @test genus(r[1]) == genus(M)
      @test saved(d) == Set(half_gram.(r))
    end
  end
  @test_throws ArgumentError enumerate_definite_genus(L; save_partial = true)
  @test_throws ArgumentError enumerate_definite_genus(L; use_mass = false)

  # a genus with four classes in a single spinor genus
  L4 = dg([1, 1, 23])
  for M in [rescale(L4, 1//2), L4]
    mktempdir() do d
      r = enumerate_definite_genus(M; save_partial = true, save_path = d)
      @test saved(d) == Set(half_gram.(r))
      @test length(r) == 4
      @test is_complete(r)
    end
  end
  r4 = enumerate_definite_genus(genus(L4))
  @test length(r4) == 4
  @test is_complete(r4)
  r = enumerate_definite_genus(genus(L4); max = 1)
  @test length(r) == 1
  @test genus(r[1]) == genus(L4)
  for kw in [(;), (; invariant_function = rank)]
    r, m = enumerate_definite_genus(r4[[1, 2, 2]]; kw...)
    @test is_zero(m)
    @test length(r) == 4
    @test is_complete(r)
  end
  r = enumerate_definite_genus(L4; use_mass = false, stop_after = 50)
  @test length(r) == 4
  @test is_complete(r)

  # many isotropic lines: random neighbours
  Z14 = dg(ones(Int, 14))
  r, m = enumerate_definite_genus([Z14]; max = 1)
  @test length(r) == 2
  @test genus(r[2]) == genus(Z14)
  @test !is_isometric(r[1], r[2])
  @test m == mass(Z14) - sum(1//automorphism_group_order(M) for M in r)

  # continue from known lattices, with repetitions
  L2 = integer_lattice(; gram = QQ[2 -1 2; -1 2 -1; 2 -1 20])
  @test is_isometric(L, L2)
  for kw in [(;), (; invariant_function = rank)]
    r, m = enumerate_definite_genus([L, L2]; kw...)
    @test length(r) == 2
    @test is_zero(m)
    @test is_complete(r)
  end
  @test automorphism_group_order(Lh) == 24
  for M in [L, Lh], kw in [(;), (; invariant_function = rank)]
    mktempdir() do d
      r, m = enumerate_definite_genus([M]; save_partial = true,
                                      save_path = d, kw...)
      @test is_zero(m)
      @test is_complete(r)
      @test gram_matrix(r[1]) == gram_matrix(M)
      @test saved(d) == Set([half_gram(r[2])])
    end
  end

  # neighbours do not leave the spinor genus
  r, m = enumerate_definite_genus([L]; stop_after = 1,
                                  add_spinor_generators = false)
  @test r == [L]
  @test m == mass(L) - 1//automorphism_group_order(L)
  @test m == mass(L)//2

  # without the mass formula
  r = enumerate_definite_genus(L; use_mass = false, stop_after = 20)
  @test length(r) == 2
  @test is_complete(r)
  r, m = enumerate_definite_genus([L]; use_mass = false, stop_after = 20)
  @test is_zero(m)
  @test is_complete(r)
  @test_throws ArgumentError enumerate_definite_genus([L]; use_mass = false)
  @test_throws ArgumentError enumerate_definite_genus([L], :random;
    use_mass = false, stop_after = 1, rand_neigh = 0)
  @test_throws ArgumentError enumerate_definite_genus([L], :random;
    rand_neigh = 0)

  @test_throws ArgumentError enumerate_definite_genus([L], :foo)
  @test_throws ArgumentError enumerate_definite_genus([L]; max = 0)
  @test_throws ArgumentError enumerate_definite_genus(ZZLat[])
  @test_throws ArgumentError enumerate_definite_genus([L, dg([1, 1, 1])])
  @test_throws ArgumentError enumerate_definite_genus([L]; save_partial = true)
end

@testset "Representations of genera at the prime 2" begin
  # N is represented by the genus of L iff it embeds into a class of the genus
  function embeds(M, N)
    G = gram_matrix(N)
    GM = gram_matrix(M)
    k = rank(N)
    V = Vector{QQMatrix}[]
    for i in 1:k
      sv = [matrix(QQ, 1, rank(M), v) for (v, _) in short_vectors(M, G[i, i],
                                                                  G[i, i])]
      push!(V, vcat(sv, [-v for v in sv]))
    end
    function extend(chosen)
      i = length(chosen) + 1
      i > k && return true
      for v in V[i]
        all(j -> (chosen[j]*GM*transpose(v))[1, 1] == G[j, i], 1:(i - 1)) ||
          continue
        extend(vcat(chosen, [v])) && return true
      end
      return false
    end
    return extend(QQMatrix[])
  end
  pairs = [(QQ[1 0; 0 4], QQ[2;]),
           (QQ[4 0; 0 4], QQ[2;]),
           (QQ[3 4; 4 8], QQ[1;]),
           (QQ[1 0; 0 1], QQ[1 0; 0 2]),
           (QQ[1 0; 0 1], QQ[2;]),
           (QQ[4 1 4; 1 1 0; 4 0 8], QQ[2;]),
           (QQ[10 4 8; 4 3 4; 8 4 8], QQ[1;]),
           (QQ[1 0 0; 0 1 0; 0 0 1], QQ[2 1; 1 2]),
           (QQ[1 0 0; 0 1 0; 0 0 2], QQ[2 1; 1 2]),
           (QQ[4 1 2; 1 1 0; 2 0 2], QQ[2 2 1; 2 4 0; 1 0 2]),
           (QQ[4 0 2; 0 1 0; 2 0 2], QQ[4 2 4; 2 4 0; 4 0 8]),
           (QQ[10 1 8; 1 1 0; 8 0 8], QQ[4 2 4; 2 4 0; 4 0 8]),
           (QQ[4 1 0 2; 1 1 0 0; 0 0 4 0; 2 0 0 2], QQ[10 4 8; 4 3 4; 8 4 8]),
           (QQ[1 0 0; 0 1 0; 0 0 2], QQ[3;]),
           (QQ[2 -1 0 0; -1 2 -1 -1; 0 -1 2 0; 0 -1 0 2], QQ[2 -1; -1 2])]
  for (A, B) in pairs
    L = integer_lattice(; gram = A)
    N = integer_lattice(; gram = B)
    @test represents(genus(L), genus(N)) ==
          any(M -> embeds(M, N), representatives(genus(L)))
  end
  # the signatures have to be compatible
  @test !represents(genus(integer_lattice(; gram = QQ[1;])),
                    genus(integer_lattice(; gram = QQ[1 0; 0 1])))
  @test !represents(genus(integer_lattice(; gram = QQ[1 0; 0 1])),
                    genus(integer_lattice(; gram = QQ[-1;])))
  @test count(p -> represents(genus(integer_lattice(; gram = p[1])),
                              genus(integer_lattice(; gram = p[2]))),
              pairs) == 4
end

@testset "Genus data, rational representatives and spinor generators" begin
  # helpers for genera: invariants, reduction, rational class, spinor genera
  G = genus(root_lattice(:E, 7))
  @test Hecke.genus_info(G) == (:II, 7, 7, 2, 2, "{1}^{6}_{II}{2}^{1}_{7}")
  L = rescale(root_lattice(:A, 5), -16//3)
  G = genus(L)
  @test_throws ArgumentError Hecke.genus_info(G)
  Gred, s = Hecke.reduced_genus_with_data(G)
  @test s == -16//3
  @test Gred == genus(root_lattice(:A, 5))
  @test rescale(Gred, s) == G
  @test is_isometric(Hecke.rational_representative(G), ambient_space(L))

  # 7 is the first prime not dividing 2*det, but it is automorphous
  G = genus(integer_lattice(; gram = ZZ[6 3 0; 3 6 0; 0 0 50]))
  @test bad_primes(G) == [2, 3, 5]
  @test is_automorphous(G, 7)
  @test !is_automorphous(G, 11)
  @test Hecke.proper_spinor_generators(G) == [11]
  @test Hecke.proper_spinor_generators(rescale(G, 1//2)) == [11]

  # <1> and <2> are not rationally equivalent over QQ_3
  g1 = genus(integer_lattice(; gram = QQ[1;]), 3)
  g2 = genus(integer_lattice(; gram = QQ[2;]), 3)
  @test represents(g1, g1)
  @test !represents(g1, g2)
  @test !represents(g2, g1)
  # an odd 2-adic block of rank 2 needs an even oddity
  @test_throws ErrorException representative(ZZLocalGenus(2, [[0, 2, 1, 1, 1]]))
end

@testset "Default invariant function for genus enumeration" begin
  # isometry invariants separating the two classes of odd unimodular rank 9
  E8 = root_lattice(:E, 8)
  L1 = integer_lattice(; gram = identity_matrix(QQ, 9))
  L2 = integer_lattice(;
    gram = block_diagonal_matrix([gram_matrix(E8), QQ[1;]]))
  @test genus(L1) == genus(L2)
  i1 = Hecke.default_invariant_function(L1)
  i2 = Hecke.default_invariant_function(L2)
  @test i1 != i2
  @test length(i1) == 1 && length(i2) == 2
  @test i1[1][1][3] == 18
  @test i2[2][1][2] == [(:E, 8)]
  @test i2[2][1][4] == automorphism_group_order(E8)
  U = identity_matrix(ZZ, 9)
  for k in 1:8
    U[k, k + 1] = k
  end
  M2 = lattice(ambient_space(L2), U*basis_matrix(L2))
  @test Hecke.default_invariant_function(M2) == i2
end

@testset "Genus of a degenerate lattice" begin
  # the genus of a degenerate lattice is not defined
  @test_throws ArgumentError genus(integer_lattice(; gram = QQ[1 0; 0 0]))
  @test_throws ArgumentError genus(integer_lattice(; gram = QQ[0;]))
end
