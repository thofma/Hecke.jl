@testset "Lattice partition backtrack" begin
  PB = Hecke.LatticePartitionBacktrack
  A2 = ZZ[2 -1; -1 2]
  D4 = ZZ[2 0 -1 0; 0 2 -1 0; -1 -1 2 -1; 0 0 -1 2]
  E8 = change_base_ring(ZZ, gram_matrix(root_lattice(:E, 8)))

  # The set of short vectors: up to sign, the vectors up to the smallest norm
  # for which they generate the lattice. It does not depend on the basis,
  # also if the vectors are enumerated up to different norms.
  S = PB.ShortVectors([E8])
  @test PB.number_of_vectors(S) == 120
  @test all(p -> PB.find_point(S, PB.coordinates(S, p)) == p, [1, -1, 120])
  @test PB.find_point(S, [2, 0, 0, 0, 0, 0, 0, 0]) == 0
  bases = [(ZZ[1 0 0 0; 0 2 -1 -1; 0 -1 2 0; 0 -1 0 2],
            ZZ[1 0 0 0; 0 1 -1 0; 0 0 1 0; 0 0 0 1]),
           (ZZ[1 0 0 0; 0 2 0 0; 0 0 3 -1; 0 0 -1 3],
            ZZ[1 0 0 0; 0 1 -2 0; 0 0 1 1; 0 0 0 1])]
  for (G, T) in bases
    @test PB.number_of_vectors(PB.ShortVectors([G])) ==
          PB.number_of_vectors(PB.ShortVectors([T * G * transpose(T)]))
  end

  # isometry
  r = ZZ[0 1; -1 -1]
  for (G, F) in [(D4, ZZ[0 1 0 0; -1 0 0 0; 0 0 0 1; 0 0 -1 0]), (E8, E8)]
    n = nrows(G)
    T = identity_matrix(ZZ, n)
    T[1, 2] = 1
    T[n, 1] = -1
    forms1 = G == F ? [G] : [G, F]
    forms2 = [T * A * transpose(T) for A in forms1]
    fl, M = PB.isometry(forms1, forms2)
    @test fl
    @test all(M * forms2[i] * transpose(M) == forms1[i]
              for i in 1:length(forms1))
  end
  @test !PB.isometry([D4], [identity_matrix(ZZ, 4)])[1]
  E7A1 = gram_matrix(direct_sum(root_lattice(:E, 7), root_lattice(:A, 1))[1])
  @test !PB.isometry([2 * E8], [2 * identity_matrix(ZZ, 8)])[1]
  @test !PB.isometry([E8], [change_base_ring(ZZ, E7A1)])[1]
  @test !PB.isometry([A2, ZZ[0 1; -1 0]], [A2, ZZ[0 2; -2 0]])[1]

  # labels together with isometry: the isometry respects a vector, which is
  # given by its scalar products with the short vectors
  V = PB.enumerate_vectors(D4)
  w = ZZ[1 0 0 0] * D4
  T = identity_matrix(ZZ, 4)
  T[1, 2] = 1
  T[4, 1] = -1
  H = T * D4 * transpose(T)
  V2 = PB.enumerate_vectors(H)
  labels2 = Int[Int((w * transpose(matrix(ZZ, 1, 4, v) * T))[1, 1]) for v in V2]
  labels1 = Int[Int((w * matrix(ZZ, 4, 1, v))[1, 1]) for v in V]
  fl, M = PB.isometry([D4], [H], [(v, 0) for v in V], [(v, 0) for v in V2],
                      labels1, labels2)
  @test fl && M * H * transpose(M) == D4
  @test ZZ[1 0 0 0] * (M * T) == ZZ[1 0 0 0]
  labels2[1] += 1
  @test !PB.isometry([D4], [H], [(v, 0) for v in V], [(v, 0) for v in V2],
                     labels1, labels2)[1]

  # automorphism groups: compare generators and group order with known
  # automorphism group orders
  L0 = integer_lattice(; gram = zero_matrix(ZZ, 0, 0))
  gens, order = PB.automorphism_group(L0)
  @test order == 1

  lattices = [(root_lattice(:A, 1), 2),
              (root_lattice(:A, 2), 12),
              (root_lattice(:D, 4), 1152),
              (root_lattice(:E, 6), 103680),
              (root_lattice(:E, 8), 696729600),
              (rescale(root_lattice(:A, 3), -1//3), 48),
              (integer_lattice(; gram = ZZ[2 1 0; 1 4 1; 0 1 6]), 4),
              (direct_sum(root_lattice(:E, 7), root_lattice(:A, 5))[1],
               4180377600)]
  for (L, expected) in lattices
    gens, order = PB.automorphism_group(L)
    G = gram_matrix(L)
    @test order == expected
    @test all(g -> g * G * transpose(g) == G, gens)
  end

  # the chain data is consistent and the generators generate the whole group
  chain = PB.stabilizer_chain(PB.ShortVectors([D4]))
  @test prod(chain.orbit_lengths) == chain.order == 1152
  @test length(closure(matrix.(Ref(ZZ), chain.generators), *)) == 1152

  # without the table of scalar products
  @test PB.automorphism_group([E8]; cache_max_bytes = 0)[2] == 696729600
  S = PB.ShortVectors([D4]; cache_max_bytes = 0)
  @test PB.stabilizer_chain(S).nodes == chain.nodes

  # entries which do not fit into machine integers
  gens, order = PB.automorphism_group([ZZ(2)^70 * D4])
  @test order == 1152
  @test all(g -> g * D4 * transpose(g) == D4, gens)

  # several forms, also skew-symmetric and asymmetric ones: the centralizer
  # of a rotation of order 3 in the automorphism group of A2 has order 6
  for F in [ZZ[0 1; -1 0], r * A2]
    gens, order = PB.automorphism_group([A2, F])
    @test order == 6
    @test all(g -> g * A2 * transpose(g) == A2, gens)
    @test all(g -> g * F * transpose(g) == F, gens)
  end

  # a set with labels which is not invariant under the group of its basis
  # vectors: the group is that of the set, five of the six roots of A3
  A3 = ZZ[2 -1 0; -1 2 -1; 0 -1 2]
  five = [([1, 0, 0], 0), ([0, 1, 0], 0), ([1, 1, 0], 0), ([0, 0, 1], 0),
          ([1, 1, 1], 0)]
  @test PB.automorphism_group([A3], five, zeros(Int, 5), ones(UInt, 5))[2] == 8

  # a second form which makes the combined norm of every vector zero modulo
  # 2^64: the second set is cut at the norm of the first one
  H = ZZ[1 3; 3 11]
  i = findfirst(i -> isodd(PB.mix(i)), 1:10)
  forms = vcat([H], [zero_matrix(ZZ, 2, 2) for _ in 3:i],
               [ZZ(-invmod(BigInt(PB.mix(i)), BigInt(2)^64)) * H])
  @test PB.isometry(forms, forms)[1]

  # labels: the stabilizer of a vector, given by its scalar products with
  # the short vectors; -1 is not in the group
  labels = Int[Int((w * matrix(ZZ, 4, 1, v))[1, 1]) for v in V]
  gens, order = PB.automorphism_group([D4], [(v, 0) for v in V], labels)
  @test order == 48
  @test all(g -> g * D4 * transpose(g) == D4, gens)
  @test all(g -> ZZ[1 0 0 0] * g == ZZ[1 0 0 0], gens)

  # labels together with a form which is not symmetric
  labels = Int[v[1] for v in PB.enumerate_vectors(A2)]
  vector_set = [(v, 0) for v in PB.enumerate_vectors(A2)]
  @test PB.automorphism_group([A2, r * A2])[2] == 6
  @test PB.automorphism_group([A2, r * A2], vector_set, labels)[2] == 1
  @test PB.automorphism_group([A2], vector_set, labels)[2] == 2

  # a unimodular lattice without roots; all 928 minimal vectors look alike
  # until scalar products inside the cells are taken into account
  X29 = matrix(ZZ, 29, 29, [
      3, 1, 1, 1, 1, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
      0, 0, 0, 0, 1, 0, 1, 1, 3, -1, 1, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0,
      0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, -1, 3, 1, 0, 0,
      1, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0,
      0, 1, 1, 1, 1, 3, 1, 0, 1, 0, -1, 0, 1, 0, 0, -1, -1, 1, 1, 0, 0,
      0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1, 1, 0, 1, 0, 1, -1,
      -1, -1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0,
      1, 3, 1, 1, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0,
      1, 0, 0, 0, 0, 1, 1, 1, 1, 3, 0, 0, -1, 1, 0, 0, 0, 1, 0, 0, 1, 0,
      1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1,
      0, -1, 0, 1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1,
      1, 1, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, 1, 3, 0, 0, 0, 0, -1, 0, 0, 1,
      0, 0, 0, 1, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 3,
      0, -1, -1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1,
      0, -1, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 0, -1, 1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 3, 1, 0, 0,
      0, 0, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, 0, 0,
      -1, 0, 0, -1, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1,
      1, 0, 0, 0, -1, 0, 1, 1, 0, 0, -1, 0, 0, 0, 1, 3, 0, -1, 0, 0, 0,
      -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0,
      0, 0, 3, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1,
      0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, -1, 1,
      0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 3, 0, 1,
      0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
      0, 0, 0, 0, 0, 3, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1,
      1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, -1, 0, 0, 1, 1, 0, 0, 0,
      1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 1, -1,
      3, 0, 1, -1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0,
      -1, 0, 0, 1, 0, 0, 0, 0, 0, 3, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
      0, 0, 1, -1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, -1, 3, -1,
      0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0,
      0, -1, 1, -1, 0, -1, 3, 1, 0, 0, -1, 0, 0, 1, -1, 0, 0, 1, 0, 0,
      0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 3, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0,
      0, 0, 3, -1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0,
      1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, -1, 0, 0, 0, 3, 0, 1, 0,
      1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
      0, 0, 0, 0, 3])
  gens, order = PB.automorphism_group(integer_lattice(; gram = X29))
  @test order == 232
  @test all(g -> g * X29 * transpose(g) == X29, gens)

  # with a table of scalar products which is too small for all vectors
  S = PB.ShortVectors([X29]; cache_max_bytes = 2^14)
  @test PB.stabilizer_chain(S).order == 232
  tabulated = count(table -> !isempty(table.sets), S.tables)
  @test 0 < tabulated < PB.number_of_vectors(S)

  # bases with a long vector: the short vectors and the base do not depend
  # on the basis, and the base is not the standard basis
  for G in [D4, E8, X29]
    n = nrows(G)
    T = identity_matrix(ZZ, n)
    T[n, 1:(n - 1)] = [3 * (-1)^j for j in 1:(n - 1)]
    H = T * G * transpose(T)
    S = PB.ShortVectors([H])
    @test PB.number_of_vectors(S) == PB.number_of_vectors(PB.ShortVectors([G]))
    @test PB.find_point(S, [j == n ? 1 : 0 for j in 1:n]) == 0
    @test length(PB.Reference(S).sequence) >= n
    gens, order = PB.automorphism_group([H])
    @test order == PB.automorphism_group([G])[2]
    @test all(g -> g * H * transpose(g) == H, gens)
    fl, M = PB.isometry([G], [H])
    @test fl && M * H * transpose(M) == G
    fl, M = PB.isometry([H], [G])
    @test fl && M * G * transpose(M) == H
  end

  @test_throws ArgumentError PB.automorphism_group(hyperbolic_plane_lattice())

  # canonical forms: they do not depend on the basis, they are isometric to
  # the given forms, and they tell lattices apart
  rng = Hecke.Random.MersenneTwister(1)
  function another_basis(n)
    U = identity_matrix(ZZ, n)
    for _ in 1:(3 * n)
      E = identity_matrix(ZZ, n)
      i, j = rand(rng, 1:n), rand(rng, 1:n)
      i != j && (E[i, j] = rand(rng, -2:2))
      U = E * U
    end
    return U
  end
  D4D4 = block_diagonal_matrix([D4, D4])
  # norms which do not fit into a machine integer are refused
  @test_throws ArgumentError PB.canonical_form([ZZ(2)^70 * A2])
  for forms in [[A2], [D4], [E8], [D4D4], [X29], [A2, r * A2],
                [ZZ[2 1 0; 1 4 1; 0 1 6]]]
    canonical, T = PB.canonical_form(forms)
    @test abs(det(T)) == 1
    @test [T * F * transpose(T) for F in forms] == canonical
    W = another_basis(nrows(forms[1]))
    @test PB.canonical_form([W * F * transpose(W) for F in forms])[1] ==
          canonical
    # the table of scalar products does not change the result
    @test PB.canonical_form(forms; cache_max_bytes = 0)[1] == canonical
  end
  @test PB.canonical_form([E8])[1] != PB.canonical_form([D4D4])[1]
  @test PB.canonical_form([A2, r * A2])[1] !=
        PB.canonical_form([A2, transpose(r) * A2])[1]

  # the Leech lattice: here the canonical form relies on the automorphism
  # group, which is computed first
  Leech = change_base_ring(ZZ, gram_matrix(leech_lattice()))
  canonical, T = PB.canonical_form([Leech])
  @test T * Leech * transpose(T) == canonical[1]
  W = -identity_matrix(ZZ, 24)[24:-1:1, :]
  @test PB.canonical_form([W * Leech * transpose(W)])[1] == canonical

  # bases in which the vectors are enumerated up to different norms
  for (G, T) in bases
    @test PB.canonical_form([G])[1] ==
          PB.canonical_form([T * G * transpose(T)])[1]
  end

  # canonical forms of a lattice with a labelled set of vectors: the labels
  # single out a vector
  canonical, T = PB.canonical_form([D4], [(v, 0) for v in V], labels1)
  W = another_basis(4)
  H = W * D4 * transpose(W)
  V2 = PB.enumerate_vectors(H)
  labels2 = Int[Int((w * transpose(matrix(ZZ, 1, 4, v) * W))[1, 1]) for v in V2]
  @test PB.canonical_form([H], [(v, 0) for v in V2], labels2)[1] == canonical
  @test T * D4 * transpose(T) == canonical[1]

  # the canonical search returns the automorphism group as well: of the
  # forms, or of the forms together with the labelled set, which need not be
  # closed under negation
  for forms in [[A2], [D4], [E8], [X29], [A2, r * A2]]
    _, _, gens, order = PB.canonical_form(forms)
    @test order == PB.automorphism_group(forms)[2]
    @test all(g -> all(F -> g * F * transpose(g) == F, forms), gens)
  end
  _, _, gens, order = PB.canonical_form([D4], [(v, 0) for v in V], labels1)
  @test order == 48
  @test all(g -> g * D4 * transpose(g) == D4, gens)
  @test all(g -> ZZ[1 0 0 0] * g == ZZ[1 0 0 0], gens)
  # the triangle e_1, e_2, -e_1 - e_2 in A2 with Gram matrix [2 -1; -1 2]
  triangle = [([1, 0], 0), ([0, 1], 0), ([1, 1], 0)]
  _, _, gens, order = PB.canonical_form([ZZ[2 -1; -1 2]], triangle, [1, 1, -1])
  @test order == 6
  @test !(-identity_matrix(ZZ, 2) in gens)
  @test PB.canonical_form([ZZ[2 -1; -1 2]], triangle, [0, 0, 0])[4] == 12
  @test PB.canonical_form([ZZ[2 -1; -1 2]], triangle, [1, 1, 1])[4] == 2
  @test PB.canonical_form([zero_matrix(ZZ, 0, 0)])[3:4] == (ZZMatrix[], 1)
  @test PB.canonical_form([zero_matrix(ZZ, 0, 0)]; compute_group = false)[3:4] ==
        (nothing, nothing)

  # canonical forms of labelled sets of vectors which are not closed under
  # negation: counting scalar products leaves points alone in their cell, and
  # the points of a leaf have to span the space nevertheless
  function canonical_in_basis(W, G, vectors, labels)
    X = [(Int.(vec(collect(matrix(ZZ, 1, nrows(G), v) * inv(W)))), 0)
         for v in vectors]
    forms, T = PB.canonical_form([W * G * transpose(W)], X, labels)
    @test T * W * G * transpose(T * W) == forms[1]
    return forms
  end
  G = ZZ[3 1 1 0 0; 1 3 0 0 0; 1 0 3 0 0; 0 0 0 3 0; 0 0 0 0 3]
  scalene = block_diagonal_matrix([ZZ[10 1 2; 1 10 3; 2 3 10],
                                   ZZ[10 1 2; 1 10 4; 2 4 10]])
  for (G, labels) in [(G, [-2, -2, 2, 2, -2]), (scalene, [2, 2, 2, 1, 1, 1])]
    n = nrows(G)
    units = [Int[i == j for j in 1:n] for i in 1:n]
    canonical = canonical_in_basis(identity_matrix(ZZ, n), G, units, labels)
    @test all(canonical_in_basis(another_basis(n), G, units, labels) ==
              canonical for _ in 1:5)
  end

  # a set which does not span the space is an error
  @test_throws "span the space" PB.canonical_form(
    [identity_matrix(ZZ, 2)], [([1, 0], 0)], [0])

  # counting leaves points alone in their cell without labels as well
  G = matrix(ZZ, 17, 17, [
      2, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 1, -1, 0, -1, 0, 0, 2, -1, -1,
      0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 1, 1, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 1, -1, -1, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0,
      0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0,
      0, 0, 2, -1, 1, -1, 1, -1, 1, -1, 1, 0, -1, -1, 0, 0, 0, 0, 0, -1, 2,
      -1, 1, 0, 1, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 1, -1, 2, -1, 1, -1, 1,
      -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1, 1, -1, 2, -1, 1, -1, 0, -1, 0, 1,
      1, -1, 1, 0, 0, 1, 1, 0, 1, -1, 4, -1, 1, -1, 0, 1, 0, -1, 0, 0, 0, 0,
      0, -1, 1, -1, 1, -1, 2, -1, 1, 0, 0, 1, 1, -1, -1, 1, 0, 1, 1, 0, 1,
      -1, 1, -1, 4, -2, 1, -1, -1, -1, 1, 1, 0, -1, 0, -1, 0, -1, 0, -1, 1,
      -2, 4, 0, 0, 1, 1, -1, -1, 1, 0, 1, 1, -1, 0, -1, 0, 0, 1, 0, 4, -1,
      0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 2, 0, 0, -1, 1, -1,
      0, 1, -1, 1, -1, 1, 0, 1, -1, 1, 0, 0, 4, 1, 0, 0, 0, 0, 0, -1, 1, -1,
      1, -1, 1, -1, 1, 0, 0, 1, 4])
  canonical = PB.canonical_form([G])[1]
  for _ in 1:3
    W = another_basis(17)
    @test PB.canonical_form([lll_gram(W * G * transpose(W))])[1] == canonical
  end

  # canonical forms of random lattices of small rank in two bases, without
  # labels and with the labels v -> v * transpose(w) for a random w on the
  # vectors up to the largest norm of a basis vector
  for trial in 1:60
    n = rand(rng, 2:6)
    if isodd(trial)
      R = matrix(ZZ, n, n, rand(rng, -2:2, n, n))
      is_zero(det(R)) && continue
      G = lll_gram(R * transpose(R))
    else
      # many vectors of the same norm and few automorphisms
      G = rand(rng, 3:5) * identity_matrix(ZZ, n)
      for i in 1:(n - 1)
        G[i, i + 1] = G[i + 1, i] = rand(rng, -1:1)
      end
    end
    W = another_basis(n)
    @test PB.canonical_form([lll_gram(W * G * transpose(W))])[1] ==
          PB.canonical_form([G])[1]
    vectors = PB.enumerate_vectors(G)
    weights = rand(rng, -2:2, n)
    labels = Int[sum(v .* weights) for v in vectors]
    @test canonical_in_basis(W, G, vectors, labels) ==
          canonical_in_basis(identity_matrix(ZZ, n), G, vectors, labels)
  end

  # the search can be chosen where Hecke computes automorphism groups and
  # isometries of lattices; both searches agree
  L = root_lattice(:E, 6)
  M = lll(L)
  K, a = quadratic_field(-3)
  LK = lattice(hermitian_space(K, 2))
  for algorithm in [:partition_backtrack, :plesken_souvignier]
    @test automorphism_group_order(L; redo = true, algorithm) == 103680
    fl, T = is_isometric_with_isometry(L, M; algorithm)
    @test fl && T * gram_matrix(M) * transpose(T) == gram_matrix(L)
    @test automorphism_group_order(LK; redo = true, algorithm) == 72
    @test is_isometric_with_isometry(LK, LK; algorithm)[1]
  end
  @test_throws ArgumentError automorphism_group_generators(
                               L; redo = true, algorithm = :none)
  # Gram matrices with entries which do not fit into a machine integer
  B = rescale(root_lattice(:A, 3), ZZ(2)^70)
  @test automorphism_group_order(B) == 48
  @test is_isometric_with_isometry(B, lll(B))[1]
  # an isometry of sets with labels maps the one set onto the other and
  # respects the labels of all vectors, not only of those it is found by
  PB = Hecke.LatticePartitionBacktrack
  D4 = ZZ[2 0 -1 0; 0 2 -1 0; -1 -1 2 -1; 0 0 -1 2]
  V = PB.enumerate_vectors(D4)
  e1 = [1, 0, 0, 0]
  @test e1 in V
  with_e1(v) = (matrix(ZZ, 1, 4, e1) * D4 * matrix(ZZ, 4, 1, v))[1, 1]
  others = [v for v in V if count(!iszero, v) > 1]
  u = first(v for v in others if with_e1(v) == 1)
  u0 = first(v for v in others if with_e1(v) == 0)
  marked(x) = Int[v == e1 || v == x ? 1 : 0 for v in V]
  set = [(v, 0) for v in V]
  fl, M = PB.isometry([D4], [D4], set, set, marked(u), marked(u))
  @test fl && M * D4 * transpose(M) == D4
  @test Set([e1, u]) == Set([Int.(vec(Matrix(matrix(ZZ, 1, 4, v) * M)))
                             for v in [e1, u]])
  @test !PB.isometry([D4], [D4], set, set, marked(u), marked(u0))[1]

  # vectors with entries for which the products of the exact check do not
  # fit into machine integers: no false isometry is accepted
  G = 4 * identity_matrix(ZZ, 2)
  fl, U = PB.isometry([G], [G], [([1, 0], 0), ([0, 1], 0)],
                      [([1, 0], 0), ([2^62, 1], 0)])
  @test !fl || U * G * transpose(U) == G

  # generators for which the inverse of their coordinate matrix has entries
  # beyond machine integers, while their own entries are small
  n = 33
  V = [(Int[j == i ? 1 : (j == i + 1 ? 4 : 0) for j in 1:n], 0) for i in 1:n]
  fl, U = PB.isometry([identity_matrix(ZZ, n)], [identity_matrix(ZZ, n)], V, V)
  @test fl && U * transpose(U) == 1

  # two vectors with different norms and the same colour, which is computed
  # modulo 2^64 from several forms: both sets are cut by the same norm
  q = 15_418_833_190
  G = ZZ[2_810_020_972 0 0; 0 (q - 1) (q >> 1); 0 (q >> 1) q]
  D = ZZ[1 0 0; 0 -1 0; 0 0 1]
  L = integer_lattice(; gram = G)
  M = integer_lattice(; gram = D * G * D)
  @test is_isometric(L, M)
  @test is_isometric_with_isometry(L, L)[1]
  fl, T = is_isometric_with_isometry(L, M)
  @test fl && T * gram_matrix(M) * transpose(T) == gram_matrix(L)

  # forms whose entries modulo 2^64 are all zero or the smallest machine
  # integer: the search tells nothing apart, the exact check decides
  F = ZZ(2)^62 * ZZ[1 0; 0 5]
  fl, U = PB.isometry([2 * F, F], [2 * F, F])
  @test fl && U * F * transpose(U) == F
  @test PB.automorphism_group([2 * F, F])[2] == 4
  @test !PB.isometry([2 * F, F], [2 * F, ZZ(2)^62 * ZZ[1 0; 0 3]])[1]

  # images which only modulo 2^64 are points of the set
  V = [(Int[2^62, 1], 0), (Int[2^62, 3], 0)]
  S = PB.short_vectors([identity_matrix(ZZ, 2)], V, Int[], UInt[])
  @test PB.respects_colours(S, S, Int[1 0; 0 1])
  @test !PB.respects_colours(S, S, Int[5 0; 0 1])
  @test_throws ArgumentError PB.short_vectors(
    [identity_matrix(ZZ, 2)], [(Int[typemin(Int), 1], 0)], Int[], UInt[])

  # entries with as many bits as a machine integer holds: the forms, the
  # automorphisms and the canonical basis of ZZ^2 in the basis (1, a), (0, 1)
  @test PB.fits_int(ZZ[typemax(Int) -typemax(Int)])
  @test !PB.fits_int(ZZ[typemin(Int);;]) && !PB.fits_int(ZZ[ZZ(2)^63;;])
  a = 2^31 + 1
  W = ZZ[1 a; 0 1]
  G = W * transpose(W)
  V = [([1, -a], 0), ([0, 1], 0)]
  @test nbits(G[1, 1]) == 63
  for vectors in (V, ())
    gens, order = PB.automorphism_group([G], vectors)
    @test order == 8 && all(g -> g * G * transpose(g) == G, gens)
    fl, U = PB.isometry([G], [identity_matrix(ZZ, 2)], vectors,
                        isempty(vectors) ? () : [([1, 0], 0), ([0, 1], 0)])
    @test fl && U * transpose(U) == G
  end
  for compute_group in (true, false)
    C, T = PB.canonical_form([G], V; compute_group)
    @test C[1] == 1 && T * G * transpose(T) == C[1]
  end
  @test PB.canonical_form([G], V)[4] == 8

end
