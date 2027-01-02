@testset "Reduced characteristic vectors" begin
  # for lattices whose shortest vectors are roots, the reduced characteristic
  # vectors are computed from the minuscule vectors of the root sublattice;
  # this has to agree with the generic computation from all characteristic
  # vectors
  function generic_reduction(L)
    cv = Hecke._characteristic_vectors(L)
    cv = unique!(append!(cv, ZZMatrix[-v for v in cv]))
    return Set(vec(v) for v in Hecke._reduce_characteristic_vectors(cv, L))
  end

  n = 12
  M = zero_matrix(QQ, n+1, n)
  for i in 1:n-1
    M[i, i] = 1
    M[i, i+1] = -1
  end
  M[n, n-1] = 1
  M[n, n] = 1
  for j in 1:n
    M[n+1, j] = 1//2
  end
  # the unimodular lattice D_12^+, whose root sublattice D_12 has index 2
  Dplus = lattice(quadratic_space(QQ, identity_matrix(QQ, n)), M; is_basis=false)
  G = matrix(QQ, 4, 4, [2,0,0,0, 0,3,1,1, 0,1,3,-1, 0,1,-1,5])
  Ls = ZZLat[root_lattice(:A, 5), root_lattice(:D, 6), root_lattice(:E, 7),
             Dplus, integer_lattice(gram = G)]
  append!(Ls, root_lattices(6))
  for L in Ls
    @test Set(vec(v) for v in Hecke._reduced_characteristic_vectors_without_1(L)) == generic_reduction(L)
  end

  # the cache of minuscule tables is keyed on the ADE type of a component: its
  # fundamental roots come out in the standard numbering, so that its Cartan
  # matrix is the one of `root_lattice(t, k)`
  for L in Ls
    gram = Hecke._integral_split_gram(L)[1]
    types, components = Hecke._root_lattice_recognition_fundamental(L)
    for ((t, k), c) in zip(types, components)
      @test c*gram*transpose(c) == change_base_ring(ZZ, gram_matrix(root_lattice(t, k)))
    end
  end

  # lattices whose shortest vectors are not roots, and lattices with vectors of
  # norm one, which are split off first
  for L in [integer_lattice(gram = matrix(QQ, 2, 2, [4,1,1,4])), integer_lattice(gram = identity_matrix(QQ, 4)),
            direct_sum(integer_lattice(gram = identity_matrix(QQ, 1)), root_lattice(:D, 6))[1],
            direct_sum(integer_lattice(gram = identity_matrix(QQ, 2)), integer_lattice(gram = matrix(QQ, 2, 2, [4,1,1,4])))[1]]
    @test length(Hecke._reduced_characteristic_vectors(L)) == length(generic_reduction(L)) # the sets are only equal up to the action of the Weyl group.
  end

  # the hardcoded minuscule tables agree with what the Cartan matrix says: `d`
  # is its determinant and `adj` is `d` times its inverse. And the minuscule
  # vector of a class really solves the closest vector problem it stands for:
  # its norm is the distance of the class to the root lattice
  for (t, k) in vcat([(:A, k) for k in 1:12], [(:D, k) for k in 4:12], [(:E, k) for k in 6:8])
    R = root_lattice(t, k)
    cartan = gram_matrix(R)
    tab = Hecke._minuscule_table(t, k)
    @test tab.d == det(cartan)
    @test tab.adj == Int[Int(ZZ(x)) for x in tab.d*inv(cartan)]
    @test length(tab.data) == tab.d
    for (w, nrm) in values(tab.data)
      # `w` are weight coordinates, so the vector is `w*cartan^-1` in the
      # coordinates of `R`
      v = (matrix(QQ, 1, k, w)*inv(cartan))[1, :]
      @test Hecke._closest_vectors(R, v)[1] == nrm
    end
  end

  # the reduced characteristic vector set does not depend on the chosen basis
  U = matrix(QQ, 4, 4, [0,1,1,0, 0,0,0,-1, 0,0,-1,1, 1,-1,-1,1])
  norms(L) = sort!([(matrix(ZZ, v)*Hecke._integral_split_gram(L)[1]*transpose(matrix(ZZ, v)))[1, 1]
                    for v in Hecke._reduced_characteristic_vectors(L)])
  @test norms(integer_lattice(gram = G)) == norms(integer_lattice(gram = U*G*transpose(U)))

  # the characteristic vectors do not depend on the scale, also if the
  # entries of the Gram matrix do not fit into a machine integer
  function up_to_sign(L)
    cv = [vec(collect(v)) for v in Hecke._characteristic_vectors(L)]
    return Set(v[findfirst(!is_zero, v)] < 0 ? -v : v for v in cv)
  end
  for L in [Ls[1], Ls[4], Ls[5], integer_lattice(gram = QQ[4 1; 1 4])]
    @test up_to_sign(rescale(L, ZZ(2)^70)) == up_to_sign(L)
  end
  # nor on the sign, and their coordinates can be too large as well
  @test up_to_sign(rescale(Ls[1], -1)) == up_to_sign(Ls[1])
  N = ZZ(2)^70
  @test up_to_sign(integer_lattice(gram = QQ[1 N; N N^2+1])) ==
        Set([ZZRingElem[1, 0], ZZRingElem[N, -1]])

  # why lll is needed:
  L = integer_lattice(gram=QQ[-2 0 0 0 0 0 0 0 0 1 1 1 1 -1 0 0; 0 -2 1 -1 1 0 0 0 0 1 1 1 1 -1 1 0; 0 1 -2 1 -1 0 0 0 0 0 -1 0 -1 1 -1 0; 0 -1 1 -2 1 0 0 0 0 0 0 1 0 0 0 0; 0 1 -1 1 -2 0 0 0 0 0 -1 -1 0 1 -1 0; 0 0 0 0 0 -2 0 0 0 1 0 0 0 0 -1 -1; 0 0 0 0 0 0 -2 1 1 -1 -1 1 1 -1 1 0; 0 0 0 0 0 0 1 -2 -1 0 0 -1 -1 0 -1 0; 0 0 0 0 0 0 1 -1 -2 1 0 -1 -1 0 -1 0; 1 1 0 0 0 1 -1 0 1 -4 -2 0 -1 0 1 1; 1 1 -1 0 -1 0 -1 0 0 -2 -4 0 -1 1 -1 0; 1 1 0 1 -1 0 1 -1 -1 0 0 -4 -1 1 -1 0; 1 1 -1 0 0 0 1 -1 -1 -1 -1 -1 -4 2 -2 0; -1 -1 1 0 1 0 -1 0 0 0 1 1 2 -4 2 0; 0 1 -1 0 -1 -1 1 -1 -1 1 -1 -1 -2 2 -4 -1; 0 0 0 0 0 -1 0 0 0 1 0 0 0 0 -1 -2]);
  @test length(Hecke._reduced_characteristic_vectors(lll(L))) == 22


end

@testset "Canonical Gram matrix" begin
  # the canonical Gram matrix does not depend on the basis, it is compatible
  # with rescaling, and it separates the isometry classes of a genus
  E8 = root_lattice(:E, 8)
  D4 = root_lattice(:D, 4)
  G = QQ[3 1 1 0 0; 1 3 0 0 0; 1 0 3 0 0; 0 0 0 3 0; 0 0 0 0 3]
  Ls = ZZLat[integer_lattice(; gram = zero_matrix(QQ, 0, 0)),
             integer_lattice(; gram = QQ[-3//2;]),          # rank one
             integer_lattice(; gram = identity_matrix(QQ, 3)),
             integer_lattice(; gram = diagonal_matrix(QQ[1 0; 0 1], gram_matrix(D4))),
             integer_lattice(; gram = QQ[1 0 0; 0 7 3; 0 3 9]),
             integer_lattice(; gram = QQ[2 0; 0 6]),        # roots of norm 2 and 6
             # roots of norm 2, 4, 5, 6 and 54, of index 2 in their closure
             integer_lattice(; gram = QQ[2 0 0 0 0 -1; 0 4 0 0 0 0; 0 0 6 -3 0 0;
                                         0 0 -3 6 0 0; 0 0 0 0 5 0; -1 0 0 0 0 14]),
             # a root whose norm is too large to be reduced with
             integer_lattice(; gram = QQ[2 -1 0; -1 2 0; 0 0 3*ZZ(2)^56]),
             integer_lattice(; gram = QQ[3 1; 1 5]),        # no roots
             integer_lattice(; gram = G),
             E8, rescale(root_lattice(:E, 7), -1//3), rescale(D4, 2),
             root_lattice(:A, 6), direct_sum(E8, rescale(D4, 3))[1]]
  for L in Ls
    n = rank(L)
    C, T, gens, order = Hecke._canonical_gram_matrix(L)
    @test T * gram_matrix(L) * transpose(T) == C
    @test is_unit(det(T))
    @test order == automorphism_group_order(L)
    # the forms of the projections change the matrix, but not the group
    Cp, Tp, _, orderp = Hecke._canonical_gram_matrix(L; projections = true)
    @test Tp * gram_matrix(L) * transpose(Tp) == Cp
    @test orderp == order
    fresh = integer_lattice(; gram = gram_matrix(L), cached = false)
    @test automorphism_group_order(fresh; projections = true) == order
    @test all(g -> g * gram_matrix(L) * transpose(g) == gram_matrix(L), gens)
    if order <= 200
      # the generators generate a group of this order
      group = Set(gens)
      while true
        new = setdiff(Set(g * h for g in group for h in gens), group)
        isempty(new) && break
        union!(group, new)
      end
      @test length(group) == order
    end
    for _ in 1:3
      U = identity_matrix(ZZ, n)
      for _ in 1:(3 * n)
        i, j = rand(1:n), rand(1:n)
        i != j && add_row!(U, rand(-2:2), i, j)
      end
      M = integer_lattice(; gram = U * gram_matrix(L) * transpose(U))
      @test Hecke._canonical_gram_matrix(M)[1] == C
      @test Hecke._canonical_gram_matrix(M; projections = true)[1] == Cp
      @test is_isometric_with_isometry(L, M; projections = true)[1]
    end
    @test Hecke._canonical_gram_matrix(rescale(L, -5//7))[1] == -5//7 * C
  end
  @test_throws ArgumentError Hecke._canonical_gram_matrix(hyperbolic_plane_lattice())
  # With a cap the characteristic vectors are returned unless there are more
  # of them, or more vectors of minimal norm in a coset. The examples are
  # `A_4`, the sum of `A_4(2)` and a vector of norm 1, and the lattices
  # spanned by `k ZZ^r` and a vector of norm `m` with scalar products `k`.
  A4 = change_base_ring(ZZ, gram_matrix(root_lattice(:A, 4)))
  bordered(k, r, m) = matrix(ZZ, r + 1, r + 1,
                             [i == j ? (i > r ? m : k^2) :
                              (max(i, j) > r ? k : 0)
                              for i in 1:(r + 1), j in 1:(r + 1)])
  for (G, caps, cap, k) in [(A4, [9], 10, 10),
                            (block_diagonal_matrix([ZZ[1;;], 2*A4]),
                             [9, 10], 11, 11),
                            (bordered(2, 4, 5), [31], 32, 21),
                            (bordered(3, 9, 10), [10], 11, 11),
                            (bordered(2, 5, 7), [31, 36], 37, 37)]
    @test all(c -> Hecke._characteristic_vectors(G, c) === nothing, caps)
    @test length(Hecke._characteristic_vectors(G, cap)) == k
  end
  # the root of norm 3 is not used, since it leaves more than 1000
  # characteristic vectors
  L = integer_lattice(; gram = block_diagonal_matrix(
        [ZZ[3;;], kronecker_product(A4, change_base_ring(ZZ, gram_matrix(E8)))]))
  @test Hecke._reduced_characteristic_vectors_and_root_types(L; long_roots = true) ==
        Hecke._reduced_characteristic_vectors_and_root_types(L)
  # the roots of norm 4 and 16 have index `2^k` in the sum of `k` copies of
  # a binary lattice, so for large `k` they are not used
  for (k, used) in [(3, true), (14, false)]
    L = integer_lattice(; gram = block_diagonal_matrix(fill(ZZ[4 2; 2 5], k)))
    @test used == !isempty(Hecke._reduced_characteristic_vectors_and_root_types(
                              L; long_roots = true)[2])
    @test length(Hecke._labelled_reduced_characteristic_vectors(L)[1]) ==
          (used ? 13 : 3*k)
  end
  # the norms of the minuscule vectors of the roots of norm `2*t` have a
  # large common denominator, and their sum does not fit a machine integer
  t = ZZ(75_075_000_000_001)
  rks = [1, 2, 4, 6, 10, 12]
  G = block_diagonal_matrix(push!(
        ZZMatrix[t*change_base_ring(ZZ, gram_matrix(root_lattice(:A, r)))
                 for r in rks], ZZ[8*t + 1;;]))
  for i in cumsum(rks) .- rks .+ 1
    G[i, end] = G[end, i] = t
  end
  L = integer_lattice(; gram = G)
  set, types = Hecke._reduced_characteristic_vectors_and_root_types(
                 L; long_roots = true)
  @test types == [(:A, r) for r in rks] && length(set) == 37
  T = identity_matrix(ZZ, 36)
  for i in 1:35
    T[i, i + 1] = 1
  end
  M = integer_lattice(; gram = T*G*transpose(T))
  @test Hecke._canonical_gram_matrix(L)[1] == Hecke._canonical_gram_matrix(M)[1]
  # The long roots are not used if the vectors which are found with them do
  # not fit machine integers: a long root of norm 2^63 + 2, and long roots of
  # norm 2^63 - 2 with a coset of norm 5*2^61 in their primitive closure.
  d = ZZ(2)^61
  for (G, o) in [(ZZ[2 1; 1 d + 1], 4),
                 (block_diagonal_matrix(fill(ZZ[2 1; 1 d], 5)), 4^5*120)]
    L = integer_lattice(; gram = G)
    f = Hecke._reduced_characteristic_vectors_and_root_types
    @test f(L; long_roots = true) == f(L)
    @test Hecke._canonical_gram_matrix(L)[4] == o
  end
  # the shortest vector `[-N, 1]` has an entry which does not fit
  N = ZZ(2)^64
  L = integer_lattice(; gram = 3*ZZ[1 N; N N^2 + 1])
  @test Hecke._int_or_big(T -> T[N]) == [N]
  @test Hecke._characteristic_vectors(L) == [ZZ[1 0], ZZ[N -1]]
  @test_throws OverflowError Hecke._reduced_characteristic_vectors(L)
  # the minimum 7 is not a diagonal entry and does not divide the determinant
  @test isempty(Hecke._long_fundamental_roots(
          ZZ[8 4 4 0; 4 8 5 0; 4 5 9 -1; 0 0 -1 10], ZZMatrix[]))
  # roots of norm greater than 2 are found with big integers as well
  @test Hecke._long_fundamental_roots(ZZ[2 -1 0; -1 2 0; 0 0 3*ZZ(2)^70],
                                      ZZMatrix[ZZ[1 0 0], ZZ[0 1 0]]) ==
        ZZMatrix[ZZ[0 0 1]]

  # the two even unimodular lattices of rank 16 have the same theta series
  n = 16
  M = zero_matrix(QQ, n + 1, n)
  for i in 1:(n - 1)
    M[i, i] = 1
    M[i, i + 1] = -1
  end
  M[n, n - 1] = M[n, n] = 1
  M[n + 1, :] = fill(QQ(1, 2), n)
  Dplus = lattice(quadratic_space(QQ, identity_matrix(QQ, n)), M; is_basis = false)
  C = Hecke._canonical_gram_matrix(direct_sum(E8, E8)[1])[1]
  @test genus(Dplus) == genus(direct_sum(E8, E8)[1])
  @test Hecke._canonical_gram_matrix(Dplus)[1] != C
  @test Hecke._canonical_gram_matrix(integer_lattice(; gram = QQ[1 0; 0 6]))[1] !=
        Hecke._canonical_gram_matrix(integer_lattice(; gram = QQ[2 0; 0 3]))[1]

  # without the automorphism group, also in rank at most one and with a
  # summand spanned by vectors of norm one
  for G in [zero_matrix(QQ, 0, 0), QQ[3;;], QQ[1 0; 0 6], QQ[1 0 0; 0 1 0; 0 0 3],
            QQ[2 1; 1 3], gram_matrix(E8)]
    L = integer_lattice(; gram = G)
    C, T, gens, order = Hecke._canonical_gram_matrix(L; compute_group = false)
    @test (C, T) == Hecke._canonical_gram_matrix(L)[1:2]
    @test gens === nothing && order === nothing
  end
end
