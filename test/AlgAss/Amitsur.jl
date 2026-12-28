# Test component arithmetic, the Amitsur coboundary and the public split map.
@testset "Amitsur splitting" begin
  Amitsur = Hecke.Amitsur

  function check_map(A, result, scalar)
    ok, h = result
    @test ok
    @test domain(h) === A
    @test codomain(h) isa MatAlgebra
    @test base_ring(codomain(h)) === base_ring(A)
    @test dim(codomain(h)) == dim(A)
    @test h(one(A)) == one(codomain(h))
    B = basis(A)
    @test all(h(x * y) == h(x) * h(y) for x in B, y in B)
    @test all(h(scalar * x) == scalar * h(x) for x in B)
    @test all(preimage(h, h(x)) == x for x in B)
    ih = inv(h)
    @test all(h(ih(x)) == x for x in basis(codomain(h)))
  end

  function check_nonsplit(A)
    ok, h = is_split_with_map(A)
    @test !ok
    @test domain(h) === A
    @test codomain(h) isa MatAlgebra
    @test base_ring(codomain(h)) === base_ring(A)
    @test dim(codomain(h)) == dim(A)
    @test all(x -> iszero(h(x)), basis(A))
  end

  function fixture(g)
    K, n = base_ring(g), degree(g)
    M = matrix_algebra(K, n)
    A, _ = StructureConstantAlgebra(M)
    u = A(coefficients(M(companion_matrix(g))))
    V = zero_matrix(K, n, n)
    V[n, 1] = one(K)
    v = A(coefficients(M(V)))
    to_A = Amitsur.basis_change(Hecke.powers(u, n - 1), v)
    return A, (; u, v, g, to_A)
  end

  function check_components(g, fully_split)
    K, n = base_ring(g), degree(g)
    A, data = fixture(g)
    F = structure_constant_algebra(g)
    u = n == 1 ? -coeff(g, 0) * one(F) : F[2]
    C, from_A, G = Amitsur.cocycle_coefficients(F, data.u, data.v; to_A=data.to_A)
    @test n == 1 || any(!iszero, C[2:end])
    pairs = Amitsur.pair_components(g)
    points = Amitsur.triple_components(pairs)
    c = Amitsur.cocycle_values(pairs, points, C)
    d = K === QQ ? 1 : absolute_degree(K)
    @test sum(absolute_degree(parent(p.z)) for p in pairs.components) == n^2 * d
    @test sum(absolute_degree(parent(p.y)) for p in points) == n^3 * d
    @test (length(points) == n^3) == fully_split

    B = matrix(K, [K(i + 2 * j) for i in 1:n, j in 1:n])
    @test Amitsur.reconstruct_pair(pairs, Amitsur.project_pair(pairs, B)) == B
    values = [p.z + i for (i, p) in enumerate(pairs.components)]
    @test Amitsur.project_pair(pairs, Amitsur.reconstruct_pair(pairs, values)) == values

    function middle_trace(values)
      sums = [zero(parent(p.z)) for p in pairs.components]
      for (p, value) in zip(points, values)
        L = parent(pairs.components[p.outer].z)
        sums[p.outer] += parent(value) === L ? value : tr(value)
      end
      return Amitsur.reconstruct_pair(pairs, sums)
    end

    # For rank-one v, c depends only on y, so b(x,z) = c(x).
    B = zero_matrix(K, n, n)
    for i in 1:n
      B[i, 1] = C[i][1, 1]
    end
    b = Amitsur.project_pair(pairs, B)
    @test [yz * xy / xz for (yz, xz, xy) in Amitsur.face_values(points, b)] == c
    h = Amitsur.splitting_map(A, u, from_A, B, G)
    @test matrix(h(data.v)) == B * G
    check_map(A, (true, h), K(2))

    if n > 1
      B = zero_matrix(K, n, n)
      B[1, 1], B[2, 1], B[1, 2] = K(10), one(K), one(K)
      @test Amitsur.face_values(points, Amitsur.project_pair(pairs, B)) ==
            [(10 + p.y + p.z, 10 + p.x + p.z, 10 + p.x + p.y) for p in points]
    end

    u_powers = Hecke.powers(data.u, n - 1)
    E = [x * data.v * z for z in u_powers for x in u_powers]
    basis_faces = map(CartesianIndices((n, n))) do I
      B = zero_matrix(K, n, n)
      B[I[1], I[2]] = one(K)
      return Amitsur.face_values(points, Amitsur.project_pair(pairs, B))
    end
    for i in eachindex(E), j in eachindex(E)
      product = [c[k] * x[3] * y[1]
                 for (k, (x, y)) in enumerate(zip(basis_faces[i], basis_faces[j]))]
      B = middle_trace(product)
      @test sum(B[x, z] * E[x + (z - 1) * n] for x in 1:n, z in 1:n) == E[i] * E[j]
    end
  end

  _, t = polynomial_ring(QQ, "t")
  K2, a = quadratic_field(2)
  _, z = polynomial_ring(K2, "z")

  @testset "Components and trace" begin
    check_components(t - 3, true)
    check_components(t^3 - t - 1, false)
    check_components((z - a) * (z^2 - 3), false)
    check_components((z - a) * (z + a) * (z - 1), true)
  end

  @testset "S-units and primes" begin
    for g in (z^2 - 3, z^2 - 1)
      pairs = Amitsur.pair_components(g)
      fields = [parent(p.z) for p in pairs.components]
      abs_to_pair = [last(absolute_simple_field(L)) for L in fields]
      for lp in (ZZRingElem[], [ZZ(2)])
        G, expg, logg = Amitsur.component_sunit_group(abs_to_pair, lp)
        @test all(logg(expg(g)) == g for g in gens(G))
        x = [L(isempty(lp) ? -1 : 2) for L in fields]
        @test expg(logg(x)) == x
        @test order(logg([-one(L) for L in fields])) == 2
      end
    end

    L, _ = quadratic_field(229)
    O = lll(maximal_order(L))
    C, mC = class_group(O)
    @test order(C) == 3
    maps = [id_hom(L)]
    ps = Amitsur.splitting_primes(maps, maps, [one(L)])
    ramified = ramified_primes(O)
    @test issubset(ramified, ps)
    @test any(p -> !(p in ramified), ps)
    classes = [preimage(mC, P) for p in ps for P in prime_ideals_over(O, p)]
    @test order(first(sub(C, classes, false))) == order(C)
    @test ZZ(7) in Amitsur.splitting_primes(maps, maps, [L(7)])

    # The Hamilton cocycle over QQ(i) has no coboundary preimage.
    pairs = Amitsur.pair_components(t^2 + 1)
    points = Amitsur.triple_components(pairs)
    c = [p.x == p.z && p.x != p.y ? -one(p.x) : one(p.x) for p in points]
    @test_throws "Could not find an S-unit coboundary" begin
      Amitsur.solve_coboundary(pairs, points, c)
    end
  end

  @testset "Split maps" begin
    for n in 1:4
      M = matrix_algebra(QQ, n)
      ok, h = is_split_with_map(M)
      @test codomain(h) === M
      check_map(M, (ok, h), QQ(2))
    end

    A = associative_algebra(QQ, reshape([QQ(2)], 1, 1, 1); one=[QQ(1//2)])
    check_map(A, is_split_with_map(A), QQ(3))

    M = matrix_algebra(QQ, 2)
    matrices = [block_diagonal_matrix([m, m]) for m in matrix.(basis(M))]
    A = matrix_algebra(QQ, matrices; is_basis = true)
    @test size(matrix(one(A))) == (4, 4)
    Random.seed!(2)
    result = is_split_with_map(A)
    @test size(matrix(one(codomain(last(result))))) == (2, 2)
    check_map(A, result, QQ(2))

    for g in (t^2 - 2, t * (t^2 - 2), t * (t - 1) * (t^2 - 2))
      A, data = fixture(g)
      check_map(A, Amitsur.split_with_map(A, data), QQ(2))
    end

    if (@long_test true) === true
      A, data = fixture(t * (t - 1) * (t + 1) * (t^2 - 2))
      check_map(A, Amitsur.split_with_map(A, data), QQ(2))
    end
  end

  @testset "Number fields and cyclic dispatch" begin
    Random.seed!(11)
    check_nonsplit(quaternion_algebra(QQ, -1, -1))
    check_nonsplit(quaternion_algebra(QQ, 2, 3))
    check_nonsplit(quaternion_algebra(K2, -1, -1))
    I, i = quadratic_field(-1)
    H = quaternion_algebra(I, -1, -1)
    check_map(H, is_split_with_map(H), i)
    M, _ = StructureConstantAlgebra(matrix_algebra(K2, 2))
    check_map(M, is_split_with_map(M), a)

    L, b = number_field(z^2 - 3, "b")
    check_nonsplit(quaternion_algebra(L, -1, -1))
    Random.seed!(11)
    M, _ = StructureConstantAlgebra(matrix_algebra(L, 2))
    check_map(M, is_split_with_map(M), b)
    _, w = polynomial_ring(L, "w")
    A, data = fixture(w^2 - b^2)
    check_map(A, Amitsur.split_with_map(A, data), b)

    N, (r, _) = number_field([t^2 - 2, t^2 - 3])
    check_nonsplit(quaternion_algebra(N, -1, -1))
    _, w = polynomial_ring(N, "w")
    A, data = fixture(w^2 - r^2)
    check_map(A, Amitsur.split_with_map(A, data), r)

    R, (s, _) = number_field([z^2 - 3, z^2 - 5])
    check_nonsplit(quaternion_algebra(R, -1, -1))
    _, w = polynomial_ring(R, "w")
    A, data = fixture(w^2 - s^2)
    check_map(A, Amitsur.split_with_map(A, data), s)

    C = cyclic_algebra(I, hom(I, I, -i), QQ(4))
    @test is_split(C)
    ok, h = is_split_with_map(C)
    @test ok && domain(h) === structure_constant_algebra(C)
    @test h(one(domain(h))) == one(codomain(h))
  end

  @testset "Invalid inputs" begin
    @test_throws ArgumentError is_split_with_map(zero_algebra(QQ))
    @test_throws ArgumentError is_split_with_map(associative_algebra(QQ, zeros(Int, 2, 2, 2)))
    @test_throws ArgumentError is_split_with_map(structure_constant_algebra(t^2 - 1))
    @test_throws ArgumentError is_split_with_map(structure_constant_algebra(t^2 - 2))
  end
end
