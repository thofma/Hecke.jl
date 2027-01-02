@testset "Internal short vector enumeration" begin
  G = matrix(ZZ, 5, 5, [10, -8, -3, -6, -8, -8, 12, 8, 5, 6, -3, 8, 16, 4, 0, -6, 5, 4, 12, 6, -8, 6, 0, 6, 14])
  ub = 10
  sv = @inferred Hecke.__enumerate_gram(Vector, G, nothing, ub)
  @test length(sv) == 4
  sv = @inferred Hecke.__enumerate_gram(Vector, G, 0, ub)
  @test length(sv) == 4

  G = matrix(ZZ, 5, 5, [192, 114, 6, -22, -5, 114, 200, -76, 63, -13, 6, -76, 144, 24, 1, -22, 63, 24, 192, 9, -5, -13, 1, 9, 60])
  ub = 1000
  sv = @inferred Hecke.__enumerate_gram(Vector, G, nothing, ub)
  @test length(sv) == 732
  sv = @inferred Hecke.__enumerate_gram(Vector, G, 0, ub)
  @test length(sv) == 732

  G = matrix(ZZ, 5, 5, [994, -215, 0, 364, -264, -215, 1926, 1039, -59, 1087, 0, 1039, 1574, -90, 757, 364, -59, -90, 1822, -76, -264, 1087, 757, -76, 966])
  ub = 10000
  sv = @inferred Hecke.__enumerate_gram(Vector, G, nothing, ub)
  @test length(sv) == 844
  sv = @inferred Hecke.__enumerate_gram(Vector, G, 0, ub)
  @test length(sv) == 844

  # Test the _short_vectors_gram_integral interface
  # The following has non-trivial LLL
  G = matrix(ZZ, 5, 5, [10, -8, -3, -6, -8, -8, 12, 8, 5, 6, -3, 8, 16, 4, 0, -6, 5, 4, 12, 6, -8, 6, 0, 6, 14])
  ub = 10
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, Int)) == 4
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, ZZRingElem)) == 4
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub)) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, Int))) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, ZZRingElem))) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub))) == 4

  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, Int; hard = true)) == 4
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, ZZRingElem; hard = true)) == 4
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub; hard = true)) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, Int; hard = true))) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, ZZRingElem; hard = true))) == 4
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub; hard = true))) == 4

  # Now one with trivial LLL
  G = identity_matrix(ZZ, 2)
  ub = 4
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, Int)) == 6
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, ZZRingElem)) == 6
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub)) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, Int))) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, ZZRingElem))) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub))) == 6

  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, Int; hard = true)) == 6
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub, ZZRingElem; hard = true)) == 6
  @test length(@inferred Hecke._short_vectors_gram_integral(Vector, G, ub; hard = true)) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, Int; hard = true))) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub, ZZRingElem; hard = true))) == 6
  @test length(collect(@inferred Hecke._short_vectors_gram_integral(Hecke.LatEnumCtx, G, ub; hard = true))) == 6
end

@testset "Integer Fincke-Pohst" begin
  # 2x2
  G = ZZ[2 1; 1 2]
  ok, r = Hecke._finckepohstint(G, 4)
  @test ok
  @test length(r) == 3
  @test all(1 <= n <= 4 for (_, n) in r)

  # E8 roots
  E8 = root_lattice(:E, 8)
  G8 = ZZ.(gram_matrix(E8))
  ok, r8 = Hecke._finckepohstint(G8, 2)
  @test ok
  @test length(r8) == 120

  # 1x1
  G1 = ZZ[3;]
  ok, r1 = Hecke._finckepohstint(G1, 6)
  @test ok
  @test length(r1) == 1
  ok, r2 = Hecke._finckepohstint(G1, 2)
  @test ok
  @test length(r2) == 0

  # 3x3 identity
  I3 = identity_matrix(ZZ, 3)
  ok, r3 = Hecke._finckepohstint(I3, 3)
  @test ok
  @test length(r3) == 13

  # D16: compare with existing implementation
  D16 = root_lattice(:D, 16)
  G16 = ZZ.(gram_matrix(D16))
  ok, r16 = Hecke._finckepohstint(G16, 4)
  @test ok
  sv16 = short_vectors(D16, 4)
  @test length(r16) == length(sv16)

  # Overflow detection
  G_big = ZZ[2 1; 1 2]
  ok, rbig = Hecke._finckepohstint(G_big, typemax(Int))
  @test !ok
  @test isempty(rbig)

  # 2 * lambda[1] = 2a does not fit in Int (lambda[1] = b[1] = a): the Int
  # path is declined, rather than failing an assertion
  a = ZZ(2)^62 + 1
  G_lambda = matrix(ZZ, 2, 2, [a, 1, 1, a])
  @test !Hecke._try_prepare_finckepohstint_small(G_lambda, Int(a))[1]
  # the norms a(x^2 + y^2) + 2xy: a at (1, 0), (0, 1), and 2a - 2, 2a + 2 at
  # (1, -1), (1, 1)
  L = integer_lattice(; gram = G_lambda)
  @test sort!([v[2] for v in short_vectors(L, 3 * a)]) == [a, a, 2a - 2, 2a + 2]
  @test sort!([v[2] for v in short_vectors_iterator(L, 3 * a)]) == [a, a, 2a - 2, 2a + 2]

  # A coefficient of the decomposition which is the smallest machine integer:
  # the vector (N, 1) of norm 1 does not fit, so the Int path is declined
  N = ZZ(typemax(Int)) + 1
  G = matrix(ZZ, 2, 2, [1, -N, -N, N^2 + 1])
  @test !Hecke._try_prepare_finckepohstint_small(G, 1)[1]
  r = Hecke.__enumerate_gram(Hecke.FinckePohstInt, G, nothing, 1, ZZRingElem,
                             identity, identity, ZZRingElem)
  @test Set(v for (v, _) in r) == Set([ZZRingElem[1, 0], ZZRingElem[N, 1]])
  @test all(n == 1 for (_, n) in r)

  # The decomposition G[per, per] = U^T * D * U with U unit upper triangular
  E8 = change_base_ring(ZZ, gram_matrix(root_lattice(:E, 8)))
  B = matrix(ZZ, 6, 6, [(7 * i * j + i^2) % 23 - 11 for i in 1:6 for j in 1:6])
  for G in [E8, ZZ[5;;], B * transpose(B) + 1, ZZ(2)^40 * (B * transpose(B) + 1) + 1,
            ZZ(2)^70 * E8 + 1]
    C = Hecke.CholeskyIntegralDenom(G)
    n = nrows(G)
    U = identity_matrix(QQ, n)
    for k in 1:n, j in (k + 1):n
      U[k, j] = C.R[k][2][j - k]
    end
    D = diagonal_matrix(QQ, [r[1] for r in C.R])
    @test transpose(U) * D * U == G[C.per, C.per]
    @test C.c[n + 1] == 1
  end
end

@testset "Integer Fincke-Pohst iterator" begin
  # Helper: collect iterator and sort for comparison
  function iter_sorted(G, M)
    iter = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G, nothing, M,
                                  ZZRingElem, identity, identity, ZZRingElem)
    r = [deepcopy(x) for x in iter]
    sort!(r, by = x -> (x[2], x[1]))
    return r
  end
  function batch_sorted(G, M)
    r = Hecke.__enumerate_gram(Hecke.FinckePohstInt, G, nothing, M,
                                ZZRingElem, identity, identity, ZZRingElem)
    sort!(r, by = x -> (x[2], x[1]))
    return r
  end

  # 2x2: basic correctness
  G = ZZ[2 1; 1 2]
  @test iter_sorted(G, ZZ(8)) == batch_sorted(G, ZZ(8))

  # 1x1
  G1 = ZZ[3;]
  @test iter_sorted(G1, ZZ(6)) == batch_sorted(G1, ZZ(6))
  @test iter_sorted(G1, ZZ(2)) == batch_sorted(G1, ZZ(2))  # no vectors

  # 3x3 identity
  I3 = identity_matrix(ZZ, 3)
  @test iter_sorted(I3, ZZ(3)) == batch_sorted(I3, ZZ(3))

  # 5x5 (same three matrices as "Internal short vector enumeration")
  G5a = matrix(ZZ, 5, 5, [10, -8, -3, -6, -8, -8, 12, 8, 5, 6, -3, 8, 16, 4, 0, -6, 5, 4, 12, 6, -8, 6, 0, 6, 14])
  @test iter_sorted(G5a, ZZ(10)) == batch_sorted(G5a, ZZ(10))

  G5b = matrix(ZZ, 5, 5, [192, 114, 6, -22, -5, 114, 200, -76, 63, -13, 6, -76, 144, 24, 1, -22, 63, 24, 192, 9, -5, -13, 1, 9, 60])
  @test length(iter_sorted(G5b, ZZ(1000))) == 732
  @test iter_sorted(G5b, ZZ(1000)) == batch_sorted(G5b, ZZ(1000))

  G5c = matrix(ZZ, 5, 5, [994, -215, 0, 364, -264, -215, 1926, 1039, -59, 1087, 0, 1039, 1574, -90, 757, 364, -59, -90, 1822, -76, -264, 1087, 757, -76, 966])
  @test length(iter_sorted(G5c, ZZ(10000))) == 844
  @test length(collect(Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G5c, ZZ(0), ZZ(10000),
                                              ZZRingElem, identity, identity, ZZRingElem))) == 844
  @test iter_sorted(G5c, ZZ(10000)) == batch_sorted(G5c, ZZ(10000))

  # E8 roots
  E8 = root_lattice(:E, 8)
  G8 = ZZ.(gram_matrix(E8))
  @test length(iter_sorted(G8, ZZ(2))) == 120
  @test iter_sorted(G8, ZZ(2)) == batch_sorted(G8, ZZ(2))

  # Lower bound: only vectors with norm >= lb
  G = ZZ[2 1; 1 2]
  iter_lb = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G, ZZ(4), ZZ(8),
                                   ZZRingElem, identity, identity, ZZRingElem)
  batch_lb = Hecke.__enumerate_gram(Hecke.FinckePohstInt, G, ZZ(4), ZZ(8),
                                    ZZRingElem, identity, identity, ZZRingElem)
  @test sort([deepcopy(x) for x in iter_lb], by = x -> (x[2], x[1])) ==
        sort(batch_lb, by = x -> (x[2], x[1]))

  # Laziness: first element without collecting all
  G = ZZ[2 1; 1 2]
  iter = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G, nothing, ZZ(8),
                                ZZRingElem, identity, identity, ZZRingElem)
  first_elem = iterate(iter)
  @test first_elem !== nothing

  # Iterator traits
  @test Base.IteratorSize(typeof(iter)) == Base.SizeUnknown()
  @test Base.eltype(typeof(iter)) == Tuple{Vector{ZZRingElem}, ZZRingElem}

  # n=0: immediately exhausted
  G0 = zero_matrix(ZZ, 0, 0)
  iter0 = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G0, nothing, ZZ(1),
                                 ZZRingElem, identity, identity, ZZRingElem)
  @test collect(iter0) == Tuple{Vector{ZZRingElem}, ZZRingElem}[]

  # Via _short_vectors_gram_integral: non-trivial LLL, hard=false and hard=true
  G = matrix(ZZ, 5, 5, [10, -8, -3, -6, -8, -8, 12, 8, 5, 6, -3, 8, 16, 4, 0, -6, 5, 4, 12, 6, -8, 6, 0, 6, 14])
  ub = 10
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, Int))) == 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, ZZRingElem))) == 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub))) == 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, Int; hard = true))) == 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, ZZRingElem; hard = true))) == 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub; hard = true))) == 4

  # Via _short_vectors_gram_integral: trivial LLL (identity matrix), hard=false and hard=true
  G = identity_matrix(ZZ, 2)
  ub = 4
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, Int))) == 6
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, ZZRingElem))) == 6
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub))) == 6
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, Int; hard = true))) == 6
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub, ZZRingElem; hard = true))) == 6
  @test length(collect(Hecke._short_vectors_gram_integral(Hecke.FinckePohstIntIterCtx, G, ub; hard = true))) == 6
end

@testset "Integer Fincke-Pohst target shift" begin
  function direct_batch(G, target, lb, ub)
    D = Hecke._finckepohst_target_denominator(target)
    return Hecke.__enumerate_gram(Hecke.FinckePohstInt, G, lb,
      ub, QQFieldElem, identity, x -> x//D^2, ZZRingElem; target)
  end

  function direct_iterator(G, target, lb, ub)
    D = Hecke._finckepohst_target_denominator(target)
    iter = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G, lb,
      ub, QQFieldElem, identity, x -> x//D^2, ZZRingElem; target)
    return [deepcopy(x) for x in iter]
  end

  G = identity_matrix(ZZ, 2)
  target = QQFieldElem[1//2, 0]
  expected = Tuple{Vector{ZZRingElem}, QQFieldElem}[
    ([0, 0], 1//4), ([1, 0], 1//4)]
  @test issetequal(direct_batch(G, target, nothing, ZZ(1)), expected)
  @test issetequal(direct_iterator(G, target, nothing, ZZ(1)), expected)

  # A zero target in CVP mode still includes zero and both signs.
  target = QQFieldElem[0, 0]
  batch = direct_batch(G, target, nothing, ZZ(1))
  @test issetequal(first.(batch), Vector{ZZRingElem}[
    [0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]])
  @test issetequal(direct_iterator(G, target, nothing, ZZ(1)), batch)

  # Force the ZZRingElem preprocessing path using a large target denominator.
  D = ZZ(2)^32
  target = QQFieldElem[QQ(1, D)]
  G = identity_matrix(ZZ, 1)
  batch = direct_batch(G, target, nothing, D^2)
  @test length(batch) == 2
  @test issetequal(first.(batch), Vector{ZZRingElem}[[0], [1]])
  @test issetequal(direct_iterator(G, target, nothing, D^2), batch)

  # The large path must also preserve coordinates which do not fit in Int.
  a = ZZ(typemax(Int)) + 1
  target = QQFieldElem[QQ(a)]
  expected = Tuple{Vector{ZZRingElem}, QQFieldElem}[([a], 0)]
  @test direct_batch(G, target, nothing, ZZ(0)) == expected
  @test direct_iterator(G, target, nothing, ZZ(0)) == expected
end

@testset "Bounds of short and close vectors" begin
  # rational lower bounds and bounds beyond machine integers, compared with
  # a brute force search
  L = integer_lattice(; gram = QQ[1 1//2; 1//2 2])
  q(x, y) = x^2 + x * y + 2 * y^2
  box = [(x, y) for x in -4:4 for y in -3:3 if (x, y) != (0, 0)]
  for (lb, ub) in [(7//2, 7//2), (1//2, 7//2), (3//2, 4), (QQ(3//2), 9//2),
                   (1, 9//2), (0, 7//2), (2, 2)]
    n = div(count(x -> lb <= q(x...) <= ub, box), 2)
    sv = short_vectors(L, lb, ub)
    @test length(sv) == n
    @test all(x -> x[2] == q(x[1]...) && QQ(lb) <= x[2] <= QQ(ub), sv)
    @test length(collect(short_vectors_iterator(L, lb, ub))) == n
  end
  @test length(short_vectors(L, 1//2, 7//2)) == 3

  # a times the norms 2, 6, 8 of A2, which have 6 vectors each
  a = ZZ(2)^70
  G = a * ZZ[2 1; 1 2]
  L = integer_lattice(; gram = G)
  for sv in (short_vectors(L, 2 * a + 1, 8 * a),
             collect(short_vectors_iterator(L, 2 * a + 1, 8 * a)))
    @test sort!(last.(sv)) == [6 * a, 6 * a, 6 * a, 8 * a, 8 * a, 8 * a]
    @test all(sv) do (x, n)
      w = matrix(ZZ, 1, 2, x)
      return (w * G * transpose(w))[1, 1] == n
    end
  end
  @test length(short_vectors(L, 8 * a)) == 9
  @test isempty(short_vectors(L, 2 * a + 1, 6 * a - 1))

  # the close vectors of a*A2 are those of A2, with distances scaled by a
  A2 = integer_lattice(; gram = ZZ[2 1; 1 2])
  v = QQFieldElem[1//2, 1//3]
  for (lb, ub) in [(QQ(0), QQ(3//2)), (QQ(1//2), QQ(5//2))]
    expected = [(x, a * d) for (x, d) in close_vectors(A2, v, lb, ub)]
    @test !isempty(expected)
    for algorithm in (:fincke_pohst, :embedding)
      @test issetequal(close_vectors(L, v, a * lb, a * ub; algorithm), expected)
      cv = [deepcopy(x) for x in
            close_vectors_iterator(L, v, a * lb, a * ub; algorithm)]
      @test issetequal(cv, expected)
    end
  end
  @test issetequal(close_vectors(L, v, 3 * a // 2),
                   [(x, a * d) for (x, d) in close_vectors(A2, v, 3//2)])
end

@testset "Elements of bounded norm in a quaternion order" begin
  # the Hurwitz order has 24 units and 24 elements of reduced norm 2; they
  # are enumerated up to sign
  O = maximal_order(quaternion_algebra(QQ, -1, -1))
  for b in 1:2
    els = enumerate(O, b, true)
    @test length(els) == 12
    @test all(x -> normred(elem_in_algebra(x)) == b, els)
    @test !any(x -> -x in els, els)
  end
  @test length(enumerate(O, 2)) == 24
end

@testset "Integer Fincke-Pohst with rows" begin
  # The vectors as rows are those with big integers, each one a new matrix,
  # also if their entries do not fit into machine integers, with either
  # context and with a transformation of the basis.
  N = ZZ(2)^64
  A3 = ZZ[2 -1 0; -1 2 -1; 0 -1 2]
  B = ZZ[1 0 0; N 1 0; -N 3 1]
  for G in [A3, B * A3 * transpose(B), ZZ(2)^70 * A3]
    m = minimum(diagonal(lll_gram(G)))
    for T in [Hecke.FinckePohstInt, Hecke.FinckePohstIntIterCtx]
      rows = collect(Hecke._short_vectors_gram_integral(T, G, m, 2 * m, ZZMatrix))
      vecs = collect(Hecke._short_vectors_gram_integral(T, G, m, 2 * m, ZZRingElem))
      @test rows isa Vector{Tuple{ZZMatrix, QQFieldElem}}
      @test length(rows) == 9 && allunique(objectid.(first.(rows)))
      @test [(v[1, :], l) for (v, l) in rows] == vecs
    end
  end
  G = B * A3 * transpose(B)
  @test_throws InexactError Hecke._short_vectors_gram_integral(
    Hecke.FinckePohstInt, G, ZZ(2), ZZ(4), Int)
  @test Hecke._shortest_vectors_gram(Hecke.FinckePohstInt, G;
                                     elem_type = ZZMatrix)[2] isa Vector{ZZMatrix}
  # with a target the signs are kept
  for T in [Hecke.FinckePohstInt, Hecke.FinckePohstIntIterCtx]
    rows = collect(Hecke.__enumerate_gram(
      T, identity_matrix(ZZ, 2), nothing, ZZ(1), QQFieldElem, identity,
      x -> x//4, ZZMatrix; target = QQFieldElem[-1//2, 0]))
    @test issetequal(rows, [(ZZ[0 0], QQ(1, 4)), (ZZ[-1 0], QQ(1, 4))])
  end
  # rank 0
  G0 = zero_matrix(ZZ, 0, 0)
  @test isempty(Hecke.__enumerate_gram(Hecke.FinckePohstInt, G0, nothing, 3,
                                       Int, identity, identity, ZZMatrix))
  it = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G0, nothing, 3,
                              Int, identity, identity, ZZMatrix)
  @test eltype(it) == Tuple{ZZMatrix, Int} && isempty(collect(it))
end

@testset "Fincke-Pohst entry points" begin
  # rank 0, with and without target, and a pseudo-Cholesky denominator
  # which needs Int64 (both diagonal entries are the prime 4099)
  G0 = zero_matrix(ZZ, 0, 0)
  @test isempty(Hecke.__enumerate_gram(Hecke.FinckePohstInt, G0, nothing, 3,
                                       Int, identity, identity, Int))
  it = Hecke.__enumerate_gram(Hecke.FinckePohstIntIterCtx, G0, nothing, 3,
                              Int, identity, identity, Int;
                              target = QQFieldElem[])
  @test isempty(collect(it))
  G = ZZ[4099 1; 1 4099]
  sv = Hecke.__enumerate_gram(Vector, G, nothing, 4100)
  @test length(sv) == 2
  @test all(x -> abs.(x[1]) in ([0, 1], [1, 0]) && x[2] == 4099, sv)
  sv = Hecke.__enumerate_gram(Vector, G, nothing, 8196)
  @test sort!([x[2] for x in sv]) == [4099, 4099, 8196]
  # small pseudo-Cholesky denominator (Int branch): the roots of A_2
  for l in (nothing, 1)
    sv = Hecke.__enumerate_gram(Vector, ZZ[2 -1; -1 2], l, 2)
    @test all(x -> x[2] == 2, sv)
    @test sort!([x[1][findfirst(!iszero, x[1])] < 0 ? -x[1] : x[1]
                  for x in sv]) == [[0, 1], [1, 0], [1, 1]]
  end
end
