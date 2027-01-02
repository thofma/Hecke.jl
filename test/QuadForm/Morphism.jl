@testset "Morphism" begin
  L = integer_lattice(gram = zero_matrix(ZZ, 0, 0))
  @test_throws ArgumentError minimum(L)
  @test (@inferred short_vectors(L, 1)) == []
  @test (@inferred short_vectors(L, 1, 2)) == []

  G = ZZ[2 1 -1 -1 -1 1 1 -1 0 0 0 0 0 0 0 0; 1 2 -1 -1 -1 1 1 -1 0 0 0 0 0 0 0 0; -1 -1 2 0 1 0 -1 1 0 0 0 0 0 0 0 0; -1 -1 0 2 1 -1 0 0 0 0 0 0 0 0 0 0; -1 -1 1 1 2 0 -1 0 0 0 0 0 0 0 0 0; 1 1 0 -1 0 2 0 -1 0 0 0 0 0 0 0 0; 1 1 -1 0 -1 0 2 -1 0 0 0 0 0 0 0 0; -1 -1 1 0 0 -1 -1 2 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 2 1 1 0 1 1 1 0; 0 0 0 0 0 0 0 0 1 2 1 0 1 1 0 0; 0 0 0 0 0 0 0 0 1 1 2 0 0 0 1 0; 0 0 0 0 0 0 0 0 0 0 0 2 1 0 -1 0; 0 0 0 0 0 0 0 0 1 1 0 1 4 1 0 1; 0 0 0 0 0 0 0 0 1 1 0 0 1 4 0 0; 0 0 0 0 0 0 0 0 1 0 1 -1 0 0 8 1; 0 0 0 0 0 0 0 0 0 0 0 0 1 0 1 18]
  L = integer_lattice(gram=G)
  @test length(shortest_vectors(L)) == 127

  A2 = root_lattice(:A, 2)
  Hecke.assert_has_automorphisms(A2, redo=true, try_small=false)
  @test automorphism_group_order(A2) == 12

  L = integer_lattice(gram=ZZ[3 1 -1 1 1 0 -1 -1 0 -1 1 0 -1 1 0 0 -1 1 1 -1 0 0 0 0 0 0; 1 3 1 1 0 1 0 0 -1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1; -1 1 3 -1 0 0 0 1 -1 0 1 0 0 0 0 0 0 -1 -1 1 0 0 1 -1 1 1; 1 1 -1 3 1 1 -1 0 0 1 0 1 0 0 1 0 0 0 1 -1 0 1 0 1 0 0; 1 0 0 1 3 1 -1 1 1 0 0 0 -1 1 0 0 -1 1 1 -1 0 0 1 0 1 0; 0 1 0 1 1 3 1 0 1 0 0 1 0 1 0 0 0 0 0 0 1 0 0 0 0 1; -1 0 0 -1 -1 1 3 -1 1 0 -1 0 1 0 0 0 0 0 0 1 0 0 -1 0 -1 0; -1 0 1 0 1 0 -1 3 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 1 0; 0 -1 -1 0 1 1 1 0 3 -1 -1 1 -1 1 0 -1 0 1 1 0 0 1 0 1 0 0; -1 0 0 1 0 0 0 0 -1 3 0 0 1 -1 0 0 0 0 0 0 0 0 0 0 0 0; 1 1 1 0 0 0 -1 0 -1 0 3 0 0 1 0 0 0 0 0 0 0 0 1 0 1 1; 0 0 0 1 0 1 0 0 1 0 0 3 -1 0 0 -1 0 0 0 0 0 1 0 0 0 1; -1 0 0 0 -1 0 1 0 -1 1 0 -1 3 -1 0 0 0 -1 0 0 0 0 0 0 -1 -1; 1 0 0 0 1 1 0 0 1 -1 1 0 -1 3 0 0 0 0 1 0 1 0 0 0 1 0; 0 0 0 1 0 0 0 0 0 0 0 0 0 0 3 1 1 0 0 0 -1 1 0 1 0 0; 0 0 0 0 0 0 0 0 -1 0 0 -1 0 0 1 3 0 0 0 0 0 -1 0 0 1 0; -1 0 0 0 -1 0 0 1 0 0 0 0 0 0 1 0 3 0 -1 1 0 0 0 1 0 0; 1 0 -1 0 1 0 0 0 1 0 0 0 -1 0 0 0 0 3 1 0 -1 0 0 1 0 0; 1 0 -1 1 1 0 0 0 1 0 0 0 0 1 0 0 -1 1 3 -1 0 1 0 1 0 -1; -1 0 1 -1 -1 0 1 0 0 0 0 0 0 0 0 0 1 0 -1 3 0 0 -1 0 0 1; 0 0 0 0 0 1 0 0 0 0 0 0 0 1 -1 0 0 -1 0 0 3 0 0 -1 0 0; 0 0 0 1 0 0 0 0 1 0 0 1 0 0 1 -1 0 0 1 0 0 3 0 1 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 0 0 0 0 0 0 0 -1 0 0 3 0 1 0; 0 0 -1 1 0 0 0 0 1 0 0 0 0 0 1 0 1 1 1 0 -1 1 0 3 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 -1 1 0 1 0 0 0 0 0 0 1 0 3 1; 0 1 1 0 0 1 0 0 0 0 1 1 -1 0 0 0 0 0 -1 1 0 0 0 0 1 3])
  Hecke.__assert_has_automorphisms(L; use_everything=true);
  @test 18720000 == L.automorphism_group_order

  A = [[2 -1 0 0 0 0; -1 2 -1 0 0 0; 0 -1 2 -1 0 0; 0 0 -1 2 -1 0; 0 0 0 -1 2 0; 0 0 0 0 0 20], [2 0 0 0 -1 -1; 0 2 0 -1 0 -1; 0 0 2 -1 1 0; 0 -1 -1 4 1 2; -1 0 1 1 4 1; -1 -1 0 2 1 4], [2 -1 1 0 0 0; -1 2 -1 0 0 0; 1 -1 2 0 0 0; 0 0 0 2 0 0; 0 0 0 0 2 1; 0 0 0 0 1 8], [2 1 -1 -1 0 0; 1 2 -1 -1 0 0; -1 -1 2 1 0 0; -1 -1 1 2 0 0; 0 0 0 0 2 0; 0 0 0 0 0 12], [2 -1 0 0 0 -1; -1 2 0 0 0 0; 0 0 2 0 1 0; 0 0 0 2 1 0; 0 0 1 1 4 0; -1 0 0 0 0 4], [2 -1 1 0 -1 -1; -1 2 -1 0 1 1; 1 -1 2 0 0 0; 0 0 0 2 0 0; -1 1 0 0 4 1; -1 1 0 0 1 6], [2 -1 1 1 -1 0; -1 2 -1 -1 0 0; 1 -1 2 0 0 0; 1 -1 0 2 -1 0; -1 0 0 -1 2 0; 0 0 0 0 0 30]]
  # Genus representatives of some genus
  L = [integer_lattice(gram=matrix(QQ,6,6,i),cached=false) for i in A]
  # mass formula
  @test sum(1//automorphism_group_order(i) for i in L) == mass(genus(L[1]))
  # hardcoded orders
  orders = ZZRingElem[2880, 64, 384, 960, 192, 384, 7680]
  @test  orders == automorphism_group_order.(L)
  # test different options
  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=false, compress=false, redo=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=false, redo=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=false, redo=true, search_fixed_vectors=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=false, redo=true, search_fixed_vectors=false)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=true, redo=true, search_fixed_vectors=false)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=true, redo=true, search_fixed_vectors=false, short_vectors_direct=true)
  end
  @test  orders == automorphism_group_order.(L)
  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=true, compress=true, redo=true, search_fixed_vectors=true, short_vectors_direct=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=false, compress=true, redo=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=false, use_weyl=true, compress=true, redo=true)
  end
  @test  orders == automorphism_group_order.(L)

  for i in L
    Hecke.__assert_has_automorphisms(i; use_everything=false, use_weyl=true, use_projections=true, compress=true, redo=true)
  end
  @test  orders == automorphism_group_order.(L)

  # Non-integral lattices: norm one vectors are split off in an integral
  # rescaling. Scaling a form does not change its automorphisms.
  let
    A2 = ZZ[2 -1; -1 2]
    E8 = change_base_ring(ZZ, gram_matrix(root_lattice(:E, 8)))
    for (G, o) in [(diagonal_matrix(ZZ[1;], A2), 24),
                   (diagonal_matrix(A2, ZZ[3;]), 24),
                   (identity_matrix(ZZ, 3), 48), (E8, 696729600)]
      for a in [1//2, 1//3, -1//5]
        L = rescale(integer_lattice(; gram = G), a)
        @test automorphism_group_order(L) == o
        @test all(g * gram_matrix(L) * transpose(g) == gram_matrix(L)
                  for g in automorphism_group_generators(L))
      end
    end
  end

  L = integer_lattice(; gram = ZZ[-2 0 0 0 1 1 -1 -1 -1 -1 -1 -1 1 1 1 -1 -1; 0 -2 1 1 0 0 -1 -1 -1 1 -1 1 1 1 1 1 1; 0 1 -2 0 0 0 0 1 0 -1 0 -1 0 -1 0 -1 -1; 0 1 0 -2 0 0 0 0 0 -1 0 -1 0 0 -1 0 0; 1 0 0 0 -2 0 1 0 1 1 1 1 -1 -1 0 0 1; 1 0 0 0 0 -2 0 0 1 1 1 1 0 -1 0 1 1; -1 -1 0 0 1 0 -4 -2 -2 -1 -2 -1 2 0 0 1 -1; -1 -1 1 0 0 0 -2 -4 0 1 0 1 2 0 1 0 0; -1 -1 0 0 1 1 -2 0 -4 -2 -3 -2 2 2 1 1 0; -1 1 -1 -1 1 1 -1 1 -2 -4 -1 -3 0 0 0 0 -2; -1 -1 0 0 1 1 -2 0 -3 -1 -4 -1 2 2 0 1 0; -1 1 -1 -1 1 1 -1 1 -2 -3 -1 -4 0 0 0 -1 -2; 1 1 0 0 -1 0 2 2 2 0 2 0 -4 -1 -1 -1 0; 1 1 -1 0 -1 -1 0 0 2 0 2 0 -1 -4 -1 0 -1; 1 1 0 -1 0 0 0 1 1 0 0 0 -1 -1 -4 1 -1; -1 1 -1 0 0 1 1 0 1 0 1 -1 -1 0 1 -4 -1; -1 1 -1 0 1 1 -1 0 0 -2 0 -2 0 -1 -1 -1 -4]);
  @test Hecke.reduced_automorphism_group_order(L)==2

  L = integer_lattice(gram=QQ[3 1 -1 1 1 0 -1 -1 0 -1 1 0 -1 1 0 0 -1 1 1 -1 0 0 0 0 0 0; 1 3 1 1 0 1 0 0 -1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1; -1 1 3 -1 0 0 0 1 -1 0 1 0 0 0 0 0 0 -1 -1 1 0 0 1 -1 1 1; 1 1 -1 3 1 1 -1 0 0 1 0 1 0 0 1 0 0 0 1 -1 0 1 0 1 0 0; 1 0 0 1 3 1 -1 1 1 0 0 0 -1 1 0 0 -1 1 1 -1 0 0 1 0 1 0; 0 1 0 1 1 3 1 0 1 0 0 1 0 1 0 0 0 0 0 0 1 0 0 0 0 1; -1 0 0 -1 -1 1 3 -1 1 0 -1 0 1 0 0 0 0 0 0 1 0 0 -1 0 -1 0; -1 0 1 0 1 0 -1 3 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 1 0; 0 -1 -1 0 1 1 1 0 3 -1 -1 1 -1 1 0 -1 0 1 1 0 0 1 0 1 0 0; -1 0 0 1 0 0 0 0 -1 3 0 0 1 -1 0 0 0 0 0 0 0 0 0 0 0 0; 1 1 1 0 0 0 -1 0 -1 0 3 0 0 1 0 0 0 0 0 0 0 0 1 0 1 1; 0 0 0 1 0 1 0 0 1 0 0 3 -1 0 0 -1 0 0 0 0 0 1 0 0 0 1; -1 0 0 0 -1 0 1 0 -1 1 0 -1 3 -1 0 0 0 -1 0 0 0 0 0 0 -1 -1; 1 0 0 0 1 1 0 0 1 -1 1 0 -1 3 0 0 0 0 1 0 1 0 0 0 1 0; 0 0 0 1 0 0 0 0 0 0 0 0 0 0 3 1 1 0 0 0 -1 1 0 1 0 0; 0 0 0 0 0 0 0 0 -1 0 0 -1 0 0 1 3 0 0 0 0 0 -1 0 0 1 0; -1 0 0 0 -1 0 0 1 0 0 0 0 0 0 1 0 3 0 -1 1 0 0 0 1 0 0; 1 0 -1 0 1 0 0 0 1 0 0 0 -1 0 0 0 0 3 1 0 -1 0 0 1 0 0; 1 0 -1 1 1 0 0 0 1 0 0 0 0 1 0 0 -1 1 3 -1 0 1 0 1 0 -1; -1 0 1 -1 -1 0 1 0 0 0 0 0 0 0 0 0 1 0 -1 3 0 0 -1 0 0 1; 0 0 0 0 0 1 0 0 0 0 0 0 0 1 -1 0 0 -1 0 0 3 0 0 -1 0 0; 0 0 0 1 0 0 0 0 1 0 0 1 0 0 1 -1 0 0 1 0 0 3 0 1 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 0 0 0 0 0 0 0 -1 0 0 3 0 1 0; 0 0 -1 1 0 0 0 0 1 0 0 0 0 0 1 0 1 1 1 0 -1 1 0 3 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 -1 1 0 1 0 0 0 0 0 0 1 0 3 1; 0 1 1 0 0 1 0 0 0 0 1 1 -1 0 0 0 0 0 -1 1 0 0 0 0 1 3])
  Hecke.__assert_has_automorphisms(L; redo = true, short_vectors_direct = false, use_dual = true, use_everything = true, search_invariant_subspace = false, do_lll = false, depth = 0);
  @test L.reduced_automorphism_group_order == 18720000
  Hecke.__assert_has_automorphisms(L; redo = true, short_vectors_direct = true, use_dual = true, use_everything = true, search_invariant_subspace = false, do_lll = false, depth = 0);
  @test L.reduced_automorphism_group_order == 18720000
  Hecke.__assert_has_automorphisms(L; redo = true, short_vectors_direct = true, use_dual = true, use_everything = true, search_invariant_subspace = true, do_lll = false, depth = 0);
  @test L.reduced_automorphism_group_order == 18720000

  # Reduced automorphism group order: the order of the group divided by that
  # of the Weyl group of the positive definite rescaling of scale 1, on the
  # Weyl route and when it does not run.
  let
    A2 = ZZ[2 -1; -1 2]
    red(L) = Hecke.reduced_automorphism_group_order(L)
    # the order computed first, without the Weyl route
    function red_after_order(L)
      Hecke.__assert_has_automorphisms(L; use_everything = false,
                                       use_weyl = false,
                                       use_projections = false,
                                       use_target_enum = false)
      return red(L)
    end
    @test red(integer_lattice(; gram = diagonal_matrix(ZZ[1;], A2))) == 2
    # the roots do not depend on the scale
    for s in [1, -1, 2, 3, 1//2, 1//3, 3//2]
      @test red(rescale(root_lattice(:A, 2), s)) == 2
      @test red_after_order(rescale(root_lattice(:A, 2), s)) == 2
      @test red(rescale(integer_lattice(; gram = diagonal_matrix(ZZ[1;], A2)), s)) == 2
    end
    @test red(rescale(root_lattice(:E, 8), 2)) == 1
    # entries beyond Int: A2 in the basis (1, N), (0, 1)
    B = ZZ[1 ZZ(2)^40; 0 1]
    @test red(integer_lattice(; gram = B * A2 * transpose(B))) == 2
    @test red(integer_lattice(; gram = zero_matrix(ZZ, 0, 0))) == 1
    G = diagonal_matrix(A2, A2, ZZ[5;])
    @test red_after_order(integer_lattice(; gram = G)) ==
          red(integer_lattice(; gram = G)) == 16
    L = integer_lattice(; gram = diagonal_matrix(A2, ZZ[3;]))
    @test red(rescale(L, -1)) == 4
    @test red_after_order(rescale(L, 3//2)) == red(rescale(L, 3//2)) == 4
  end

  # Roots of norm greater than 2 are used for the Weyl group: the order is
  # that of the search for the whole group.
  let
    A2 = ZZ[2 -1; -1 2]
    D4 = ZZ[2 0 -1 0; 0 2 -1 0; -1 -1 2 -1; 0 0 -1 2]
    for (G, o) in [(diagonal_matrix(A2, 3 * A2, ZZ[5;]), 288),
                   (diagonal_matrix(2 * A2, 3 * A2), 144),
                   (diagonal_matrix(ZZ[2;], 3 * D4, 3 * D4), 5308416),
                   (ZZ[2 1 0; 1 2 0; 0 0 6], 24), (ZZ[4 2; 2 10], 4)]
      L = integer_lattice(; gram = G)
      @test automorphism_group_order(L) == o
      @test all(g -> g * G * transpose(g) == G, L.automorphism_group_generators)
      M = integer_lattice(; gram = G)
      Hecke.__assert_has_automorphisms(M; use_everything = false,
                                       use_weyl = false)
      @test automorphism_group_order(M) == o
    end
  end

  # A basis which is kept although it is not reduced, since reduction does
  # not lower the largest diagonal entry: the two summands have the
  # automorphisms -1 only, so the order is 4 in every basis.
  let
    A = ZZ[2300003 766667; 766667 4600007]
    B = ZZ[2300009 766669; 766669 4600019]
    F = diagonal_matrix(A, B)
    for (i, j) in ((1, 3), (3, 1))
      U = identity_matrix(ZZ, 4)
      U[i, j] = 1
      L = integer_lattice(; gram = U * F * transpose(U))
      @test automorphism_group_order(L) == 4
    end
  end

  # The complement of the roots can have norms beyond machine integers; then
  # the roots of norm greater than 2 are not looked for.
  let
    m = 3 * ZZ(2)^60
    G = matrix(ZZ, 2, 2, [m, div(m, 2), div(m, 2), m + 1])
    @test automorphism_group_order(integer_lattice(; gram = G)) == 4
  end

  # The partition backtrack with the vectors which look like a short basis
  # vector: with the limit 0 they are used whenever the basis vectors have
  # different norms. They generate the lattice for the first norm, for the
  # second one, and only for the last one, respectively.
  let
    for (G, o) in [(ZZ[3 1 -2; 1 3 0; -2 0 4], 12), (ZZ[3 0 3; 0 4 0; 3 0 7], 16),
                   (ZZ[2 -1 0; -1 2 0; 0 0 3], 24)]
      L = integer_lattice(; gram = G)
      Hecke.__assert_has_automorphisms(L; do_lll = false, target_enum_limit = 0)
      @test automorphism_group_order(L) == o
      @test all(g -> g * G * transpose(g) == G, L.automorphism_group_generators)
    end
  end

  @testset "Gram matrix compression bounds" begin
    # Seed 2 produces a 50-bit invariant form in twisted_34.lattices#1034.
    G = matrix(ZZ, [
      2  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0;
      0  6  3  3  3 -3 -3  0 -3  3 -3 -3 -3  3  3  3  3  3;
      0  3  6  3  3 -3  0  0  0  0  0  0  0  0  0  0  0  0;
      0  3  3  6  3 -3  0  0 -3  3 -3 -3 -3  3  3  3  3  3;
      0  3  3  3  6 -3  0  0 -3  3 -3 -3 -3  3  3  3  3  3;
      0 -3 -3 -3 -3  6  0  0  0  0  0  0  0  0  0  0  0  0;
      0 -3  0  0  0  0  6  0  0  0  0  0  0  0  0 -3 -3 -3;
      0  0  0  0  0  0  0  6  3 -3 -3  3 -3 -3 -3  0  0  0;
      0 -3  0 -3 -3  0  0  3 12 -9  6  9  6 -9 -9 -6 -6 -6;
      0  3  0  3  3  0  0 -3 -9 12 -3 -9 -3  9  9  6  6  6;
      0 -3  0 -3 -3  0  0 -3  6 -3 12  3  9 -3 -3 -6 -6 -6;
      0 -3  0 -3 -3  0  0  3  9 -9  3 12  3 -9 -9 -3 -6 -6;
      0 -3  0 -3 -3  0  0 -3  6 -3  9  3 12 -3 -3 -6 -3 -3;
      0  3  0  3  3  0  0 -3 -9  9 -3 -9 -3 12  9  3  6  6;
      0  3  0  3  3  0  0 -3 -9  9 -3 -9 -3  9 12  3  6  6;
      0  3  0  3  3  0 -3  0 -6  6 -6 -3 -6  3  3 12  6  6;
      0  3  0  3  3  0 -3  0 -6  6 -6 -6 -3  6  6  6 12  9;
      0  3  0  3  3  0 -3  0 -6  6 -6 -6 -3  6  6  6  9 12;
    ])
    Random.seed!(2)
    L = integer_lattice(; gram = G, cached = false)
    @test automorphism_group_order(L; redo = true,
      short_vectors_direct = false, use_dual = true, use_everything = true,
      search_invariant_subspace = true, do_lll = false, depth = 0) == 58060800
    @test all(g -> g * G * transpose(g) == G,
              automorphism_group_generators(L; ambient_representation = false))
  end

  # Long roots of type A_9 and norm 2^61: the scalar product of the highest
  # root with twice the Weyl vector is 9 * 2^61, which is 2^61 modulo 2^64.
  let
    A9 = change_base_ring(ZZ, gram_matrix(root_lattice(:A, 9)))
    G = diagonal_matrix(ZZ[3;;], ZZ(2)^60 * A9)
    L = integer_lattice(; gram = G, cached = false)
    @test automorphism_group_order(L) == 4 * factorial(10)
  end

  # Entries beyond Int: the search first runs with Int entries allowing
  # overflows, which must not reject a candidate. Scaling a form changes
  # neither its automorphisms nor its isometries.
  let
    A2 = ZZ[2 -1; -1 2]
    J = ZZ[0 1; -1 0]
    E8 = change_base_ring(ZZ, gram_matrix(root_lattice(:E, 8)))
    X = ZZ[3 2; 1 1]
    function order_of_forms(G)
      C = Hecke.ZLatAutoCtx(G)
      Hecke.init(C)
      Hecke.auto(C)
      return Hecke._get_generators(C)[2]
    end
    for e in [63, 64, 100]
      N = ZZ(2)^e
      @test automorphism_group_order(integer_lattice(; gram = N * A2)) == 12
      @test automorphism_group_order(integer_lattice(; gram = N * E8)) ==
            696729600
      @test order_of_forms([ZZ[N 1; 1 N]]) == 4
      @test order_of_forms([N * A2, N * J]) == 6
      L = integer_lattice(; gram = ZZ[N 1; 1 N])
      M = integer_lattice(; gram = X * gram_matrix(L) * transpose(X))
      fl, T = is_isometric_with_isometry(L, M)
      @test fl
      @test T * gram_matrix(M) * transpose(T) == gram_matrix(L)
    end
  end

  @testset "Small setup with large extra forms" begin
    # Every form in both contexts must fit Int before taking the small path;
    # otherwise the exact searches must still compute the correct result.
    N = ZZ(2)^100
    I2 = identity_matrix(ZZ, 2)
    H = ZZMatrix[I2, ZZ[1 0; 0 2]]
    @test first(Hecke.try_init_small(Hecke.ZLatAutoCtx(H)))
    @test first(Hecke._try_iso_setup_small(H, H))

    for F in (ZZ[1 0; 0 N], ZZ[1 0; 0 -N], ZZ[1 N; N 1], ZZ[1 -N; -N 1])
      G = ZZMatrix[I2, F]
      C = Hecke.ZLatAutoCtx(G)
      D = Hecke.ZLatAutoCtx(H)
      @test !first(Hecke.try_init_small(C))
      @test !first(Hecke.try_init_small(C, true, ZZ(1)))
      @test !first(Hecke.try_init_small(C, false, ZZ(1); D))
      @test !first(Hecke.try_init_small(D, false, ZZ(1); D = C))
      @test !first(Hecke.try_init_small(Hecke.ZLatAutoCtx([I2, I2, F])))
      @test !first(Hecke._try_iso_setup_small(G, G))
      @test !first(Hecke._try_iso_setup_small(G, H))
      @test !first(Hecke._try_iso_setup_small(H, G))

      Hecke.init(C)
      gens, order = Hecke.auto(C)
      @test order == 4
      @test all(g * A * transpose(g) == A for g in gens for A in G)

      Ci, Co = Hecke._iso_setup(G, G)
      fl, T = Hecke.isometry(Ci, Co)
      @test fl
      @test all(T * A * transpose(T) == A for A in G)
    end
  end

  # Entries between 2^62 and 2^63: the default route, through the Weyl
  # group, cannot enumerate its target vectors with Int; the search proceeds
  # as for entries beyond Int. Scaling a form does not change its group.
  let
    N = ZZ(2)^62
    s = ZZ(2)^61 + 1
    A2 = ZZ[2 -1; -1 2]
    D4 = change_base_ring(ZZ, gram_matrix(root_lattice(:D, 4)))
    G = ZZ[N 0; 0 N+1]
    @test automorphism_group_order(integer_lattice(; gram = G)) == 4
    @test automorphism_group_order(integer_lattice(; gram = s * A2)) == 12
    L = integer_lattice(; gram = s * D4)
    @test automorphism_group_order(L) == 1152
    @test all(g * gram_matrix(L) * transpose(g) == gram_matrix(L)
              for g in automorphism_group_generators(L))
    G = diagonal_matrix(ZZ[1;], s * A2)
    @test automorphism_group_order(integer_lattice(; gram = G)) == 24
  end

  # The forms are not compressed and the retry after an unfaithful
  # compression is not needed: this crashed.
  let
    G = ZZ[2046 -1 2 2; -1 2044 1 -1; 2 1 2046 0; 2 -1 0 2044]
    L = integer_lattice(; gram = G)
    @test automorphism_group_order(L; algorithm = :plesken_souvignier) == 2
  end

  # Issue #2311: `ZLatAutoCtx`'s `init` threw `UndefRefError` whenever
  # more than 2 simultaneous Gram matrices were used, because the
  # short-vector length loop inside `init` always wrote to `w[2]`
  # instead of `w[k]`, leaving `w[3:r]` permanently undefined.
  # G4 == G2 is deliberate: it makes fingerprint's length comparison
  # loop reach (and previously crash on) the undefined w[3] slot
  # instead of bailing out earlier on an unrelated mismatch.
  let
    G1 = 2 * identity_matrix(ZZ, 3)
    G2 = 3 * identity_matrix(ZZ, 3)
    G3 = 5 * identity_matrix(ZZ, 3)
    G4 = 3 * identity_matrix(ZZ, 3)
    C = Hecke.ZLatAutoCtx([G1, G2, G3, G4])
    @test (Hecke.init(C, true); true)  # used to throw UndefRefError
  end

  @testset "Plesken-Souvignier keyword branches" begin
    # The algorithm of Plesken and Souvignier yields the known group order
    # and isometries for every selection of its preprocessing.
    A1 = QQ[2;]
    A2 = gram_matrix(root_lattice(:A, 2))
    D4 = gram_matrix(root_lattice(:D, 4))
    E6 = gram_matrix(root_lattice(:E, 6))
    B = QQ[4 1; 1 6]
    C = QQ[4 1 1; 1 4 1; 1 1 4]
    ps = :plesken_souvignier
    examples = [(diagonal_matrix(A2, B), 24), (C, 12),
                (identity_matrix(QQ, 3), 48),
                (diagonal_matrix(A2, D4), 13824), (E6, 103680),
                (diagonal_matrix(A1, A1, C), 96)]
    options = [(; algorithm = ps),
               (; algorithm = ps, try_small = false),
               (; algorithm = ps, try_small = false, bacher_depth = 2,
                  depth = 2),
               (; algorithm = ps, use_multiset = false, bacher_depth = 1),
               (; algorithm = ps, try_small = false, compress = false,
                  search_fixed_vectors = false, use_everything = false),
               (; algorithm = ps, use_everything = false, use_weyl = false),
               (; algorithm = ps, use_everything = false, use_weyl = false,
                  try_small = false),
               (; algorithm = ps, use_everything = false, use_weyl = false,
                  use_projections = false, bacher_depth = 1, depth = 1),
               (; algorithm = ps, use_dual = true, do_lll = false,
                  search_invariant_subspace = true),
               (; algorithm = ps, short_vectors_direct = true),
               (; use_everything = false, use_weyl = false)]
    for (G, order) in examples, kw in options
      L = integer_lattice(; gram = G)
      gens = automorphism_group_generators(L; ambient_representation = false,
                                           kw...)
      @test all(g * G * transpose(g) == G for g in gens)
      @test automorphism_group_order(L) == order
    end
    L = integer_lattice(; gram = C)
    @test_throws ErrorException automorphism_group_order(
      L; use_everything = false, use_projections = false)
    @test_throws ArgumentError automorphism_group_order(L; algorithm = :foo)
  end

  @testset "Plesken-Souvignier with large entries" begin
    # Gram matrices with entries beyond 2^62 and beyond machine integers:
    # the groups are the signed permutations of the basis preserving the form.
    N = ZZ(2)^70
    M = ZZ(2)^62 + 1
    examples = [(QQ[N 1; 1 N + 3], 2), (QQ[M 1; 1 M], 4),
                (QQ[N 1 2; 1 N 3; 2 3 N], 2), (QQ[N 1 1; 1 N 1; 1 1 N], 12),
                (QQ[N 1 1 0; 1 N 0 1; 1 0 N 1; 0 1 1 N], 16)]
    options = [(;), (; depth = 2, bacher_depth = 1),
               (; algorithm = :plesken_souvignier, depth = 2,
                  bacher_depth = 2)]
    for (G, order) in examples
      n = nrows(G)
      U = identity_matrix(QQ, n)
      U[1, 2] = 1
      U[1, n] += 2
      G2 = U * G * transpose(U)
      H = deepcopy(G)
      H[1, 1] += 2
      for (i, kw) in enumerate(options)
        L = integer_lattice(; gram = G)
        gens = automorphism_group_generators(L; try_small = i != 2, kw...)
        @test all(g * G * transpose(g) == G for g in gens)
        @test automorphism_group_order(L) == order
        L2 = integer_lattice(; gram = G2)
        b, T = is_isometric_with_isometry(L, L2; kw...)
        @test b
        @test T * G2 * transpose(T) == G
        @test !is_isometric(L, integer_lattice(; gram = H); kw...)
      end
    end
    # changing the sign of one edge of a triangle is not an isometry
    L = integer_lattice(; gram = QQ[N 1 2; 1 N 3; 2 3 N])
    L2 = integer_lattice(; gram = QQ[N -1 2; -1 N 3; 2 3 N])
    @test !is_isometric(L, L2)
  end

  @testset "Bacher polynomials" begin
    # A root of A_5 and one of D_4 have 8 neighbouring roots each, but
    # different Bacher polynomials; for D_4 and A_2 the numbers differ.
    A2 = gram_matrix(root_lattice(:A, 2))
    A5 = gram_matrix(root_lattice(:A, 5))
    D4 = gram_matrix(root_lattice(:D, 4))
    kw = (; algorithm = :plesken_souvignier, use_everything = false,
            use_weyl = false, use_projections = false)
    for (G, order) in [(diagonal_matrix(A5, D4), 1440 * 1152),
                       (diagonal_matrix(D4, A2), 1152 * 12)]
      n = nrows(G)
      U = identity_matrix(QQ, n)
      U[1, 2] = 1
      U[1, n] = 2
      U = U * transpose(U)
      G2 = U * G * transpose(U)
      for bacher_depth in 1:2
        L = integer_lattice(; gram = G)
        gens = automorphism_group_generators(L; bacher_depth, kw...)
        @test all(g * G * transpose(g) == G for g in gens)
        @test automorphism_group_order(L) == order
        b, T = is_isometric_with_isometry(
          L, integer_lattice(; gram = G2); bacher_depth,
          algorithm = :plesken_souvignier)
        @test b
        @test T * G2 * transpose(T) == G
      end
    end
  end

  @testset "Plesken-Souvignier isometries" begin
    # Isometries between two bases of a lattice in the convention
    # T * gram_matrix(M) * transpose(T) == gram_matrix(L), and two
    # non-isometric lattices of determinant 23 in the same genus.
    A2 = gram_matrix(root_lattice(:A, 2))
    D4 = gram_matrix(root_lattice(:D, 4))
    ps = :plesken_souvignier
    options = [(; algorithm = ps), (; algorithm = ps, use_norm_one = false),
               (; algorithm = ps, depth = 2, bacher_depth = 2),
               (; use_norm_one = false)]
    examples = [diagonal_matrix(A2, QQ[4 1; 1 6]), QQ[4 1 1; 1 4 1; 1 1 4],
                D4, 1//3 * A2, diagonal_matrix(identity_matrix(QQ, 2), A2),
                -diagonal_matrix(QQ[1;], D4)]
    for (i, G) in enumerate(examples)
      n = nrows(G)
      U = identity_matrix(QQ, n)
      U[1, 2] = 1
      U[1, n] += 2
      U = U * transpose(U)
      G2 = U * G * transpose(U)
      L = integer_lattice(; gram = G)
      L2 = integer_lattice(; gram = G2)
      # the last two have vectors of norm one, which are split off
      for kw in (i <= 4 ? options : options[[1, 3]])
        b, T = is_isometric_with_isometry(L, L2; kw...)
        @test b
        @test T * G2 * transpose(T) == G
      end
    end
    L = integer_lattice(; gram = QQ[2 1; 1 12])
    L2 = integer_lattice(; gram = QQ[4 1; 1 6])
    @test genus(L) == genus(L2)
    for kw in options
      @test is_isometric_with_isometry(L, L2; kw...) ==
            (false, zero_matrix(QQ, 0, 0))
    end
    @test_throws ArgumentError is_isometric(L, L2; algorithm = :foo)
    @test !is_isometric(L, rescale(L, 2))
    @test_throws ArgumentError is_isometric(L, rescale(L2, -1))
  end
end

@testset "Lexicographic order of row vectors" begin
  # Oscar sorts short vectors with _isless and finds the images of vectors
  # under automorphisms by binary search; the order is lexicographic.
  L = root_lattice(:D, 4)
  V = [matrix(ZZ, 1, 4, v) for (v, _) in short_vectors(L, 2)]
  append!(V, [-v for v in V])
  sort!(V; lt = Hecke._isless)
  @test length(V) == 24
  @test issorted([V[i][1, :] for i in 1:24])
  @test !Hecke._isless(V[1], V[1]) && Hecke._isless(V[1], V[2])
  for g in automorphism_group_generators(L; ambient_representation = false)
    g = change_base_ring(ZZ, g)
    perm = [searchsortedfirst(V, v * g; lt = Hecke._isless) for v in V]
    @test all(i -> V[perm[i]] == V[i] * g, 1:24)
    @test sort(perm) == 1:24
  end
  W = sort!([QQ(1, 3) * change_base_ring(QQ, v) for v in V];
            lt = Hecke._isless)
  @test W == [QQ(1, 3) * change_base_ring(QQ, v) for v in V]
  @test Hecke._isless(QQ[1//3 5], QQ[1//2 -5])
  @test !Hecke._isless(QQ[1//2 -5], QQ[1//3 5])
  @test !Hecke._isless(QQ[1//2 -5], QQ[1//2 -5])
end

@testset "Isometries and reduced groups of definite lattices" begin
  # Corner cases of the definite isometry test as called by Oscar, and the
  # cached order of the reduced automorphism group.
  A2 = root_lattice(:A, 2)
  @test Hecke.__is_isometric_with_isometry_definite(A2, root_lattice(:A, 3);
    depth = -1, bacher_depth = 0) == (false, zero_matrix(QQ, 0, 0))
  L0 = integer_lattice(zero_matrix(QQ, 0, 2); gram = QQ[1 0; 0 1])
  @test Hecke.__is_isometric_with_isometry_definite(L0, L0) ==
        (true, zero_matrix(QQ, 0, 0))
  X = QQ[2 1; 1 1]
  M = integer_lattice(X * basis_matrix(A2); gram = gram_matrix(A2))
  fl, T = Hecke.__is_isometric_with_isometry_definite(A2, M; depth = -1,
                                                       bacher_depth = 0)
  @test fl && T * gram_matrix(M) * transpose(T) == gram_matrix(A2)
  # O(D_4) is W(D_4) x| S_3
  D4 = root_lattice(:D, 4)
  @test Hecke.reduced_automorphism_group_order(D4) == 6
  @test Hecke.reduced_automorphism_group_order(D4) == 6
  @test automorphism_group_order(D4) == 6 * 192
end
