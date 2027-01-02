@testset "QuadForm/CloseVectors" begin
  L = integer_lattice(gram = matrix(QQ, 3, 3, [1, 0, 0,
                                        0, 1, 0,
                                        0, 0, 1]))
  v = [-1, 0, 0]
  b = 3//5
  cl = @inferred close_vectors(L, v, b)
  @test first.(cl) == [[-1, 0, 0]]
  # Try some different input types
  @test close_vectors(L, QQFieldElem[-1, 0, 0], b) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}
  @test close_vectors(L, ZZRingElem[-1, 0, 0], big"3"//5) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}
  @test close_vectors(L, [-1//1, 0, 0], QQ(3//5)) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}
  @test close_vectors(L, QQFieldElem[-1, 0, 0], b, Int) isa Vector{Tuple{Vector{Int}, QQFieldElem}}
  @test close_vectors(L, ZZRingElem[-1, 0, 0], big"3"//5, Int) isa Vector{Tuple{Vector{Int}, QQFieldElem}}
  @test close_vectors(L, [-1//1, 0, 0], QQ(3//5), Int) isa Vector{Tuple{Vector{Int}, QQFieldElem}}

  cl = close_vectors_iterator(L, v, b)
  @test length(@inferred collect(cl)) == 1
  @test first.(collect(cl)) == [[-1, 0, 0]]
  # Try some different input types
  @test collect(close_vectors_iterator(L, QQFieldElem[-1, 0, 0], b)) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}
  @test collect(close_vectors_iterator(L, ZZRingElem[-1, 0, 0], big"3"//5)) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}
  @test collect(close_vectors_iterator(L, [-1//1, 0, 0], QQ(3//5))) isa Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}

  @test collect(close_vectors_iterator(L, QQFieldElem[-1, 0, 0], b, Int)) isa Vector{Tuple{Vector{Int}, QQFieldElem}}
  @test collect(close_vectors_iterator(L, ZZRingElem[-1, 0, 0], big"3"//5, Int)) isa Vector{Tuple{Vector{Int}, QQFieldElem}}
  @test collect(close_vectors_iterator(L, [-1//1, 0, 0], QQ(3//5), Int)) isa Vector{Tuple{Vector{Int}, QQFieldElem}}

  v = [-1//2, 0, 0]
  b = 3//5
  cl = @inferred close_vectors(L, v, b)
  @test issetequal(first.(cl), Vector{ZZRingElem}[[-1, 0, 0], [0, 0, 0]])
  cl = @inferred close_vectors(L, v, b)
  @test issetequal(first.(collect(cl)), Vector{ZZRingElem}[[-1, 0, 0], [0, 0, 0]])

  v = [-1//3, -1//3, 0]
  b = 9//5
  cl = @inferred close_vectors(L, v, b)
  @test sort!(first.(cl)) == sort!([[0, 0, 0], [-1, 0, 0], [0, -1, 0], [-1, -1, 0],
                                    [0, 0, -1], [0, 0, 1], [-1, 0, -1], [-1, 0, 1],
                                    [0, -1, -1], [0, -1, 1]])

  v = [-1//3, -1//3, 0]
  b = 9//5
  cl = @inferred collect(close_vectors_iterator(L, v, b))
  @test sort!(first.(cl)) == sort!([[0, 0, 0], [-1, 0, 0], [0, -1, 0], [-1, -1, 0],
                                    [0, 0, -1], [0, 0, 1], [-1, 0, -1], [-1, 0, 1],
                                    [0, -1, -1], [0, -1, 1]])

  L = integer_lattice(matrix(QQ, 1, 1, [2]))
  cl = @inferred close_vectors(L, [0], 1)
  @test first.(cl) == [[0]]
  cl = @inferred collect(close_vectors_iterator(L, [0], 1))
  @test first.(cl) == [[0]]

  cl = @inferred close_vectors(L, [0], 9//2)
  @test issetequal(first.(cl), Vector{ZZRingElem}[[1], [-1], [0]])
  cl = @inferred collect(close_vectors_iterator(L, [0], 9//2))
  @test issetequal(first.(cl), Vector{ZZRingElem}[[1], [-1], [0]])

  cl = @inferred close_vectors(L, [0], 4, 4)
  @test issetequal(first.(cl), Vector{ZZRingElem}[[-1], [1]])
  cl = @inferred collect(close_vectors_iterator(L, [0], 4, 4))
  @test issetequal(first.(cl), Vector{ZZRingElem}[[-1], [1]])

  cl = @inferred close_vectors(L, [0], 9//2, 9//2)
  @test isempty(cl)
  cl = @inferred collect(close_vectors_iterator(L, [0], 9//2, 9//2))
  @test isempty(cl)

  L = integer_lattice(matrix(QQ, 1, 1, [2]); gram = matrix(QQ, 1, 1, [1//2]))
  cl = @inferred close_vectors(L, [0], 20)
  @test issetequal(first.(cl), Vector{ZZRingElem}[[i] for i in -3:3])
  cl = @inferred collect(close_vectors_iterator(L, [0], 20))
  @test issetequal(first.(cl), Vector{ZZRingElem}[[i] for i in -3:3])

  L = integer_lattice(gram = identity_matrix(QQ, 6))
  v = [-1, 0, -1, 0, -2, 0]
  u = 14//3
  cl = close_vectors(L, v, u)
  @test length(unique(cl)) == 485
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)
  cl = collect(close_vectors_iterator(L, v, u))
  @test length(unique(cl)) == 485
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)

  L = integer_lattice(gram = identity_matrix(QQ, 6))
  v = [-1, 0, -1, 0, -2, 0]
  u = 14//3
  cl = close_vectors(L, v, u)
  @test length(unique(cl)) == 485
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)
  cl = collect(close_vectors_iterator(L, v, u))
  @test length(unique(cl)) == 485
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)

  cl = close_vectors(L, v, u, u)
  @test length(cl) == 0
  cl = collect(close_vectors_iterator(L, v, u, u))
  @test length(cl) == 0

  cl = close_vectors(L, v, 3, 4)
  @test length(cl) == 412
  cl = collect(close_vectors_iterator(L, v, 3, 4))
  @test length(cl) == 412

  L = integer_lattice(matrix(QQ, 2, 2, [1, 0, 0, 2]))
  v = [1, 1]
  u = 3
  cl = close_vectors(L, v, u)
  @test length(cl) == 3
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)
  cl = collect(close_vectors_iterator(L, v, u))
  @test length(cl) == 3
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)

  u = 4
  cl = close_vectors(L, v, u)
  @test length(cl) == 7
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)
  cl = collect(close_vectors_iterator(L, v, u))
  @test length(cl) == 7
  @test all(x -> x[2] == inner_product(rational_span(L), QQ.(x[1] - v), QQ.(x[1] - v)) <= u, cl)

  L = integer_lattice(;gram = QQ[0 0; 0 0])
  @test_throws ArgumentError close_vectors(L, [1, 1], 1)
  @test_throws ArgumentError close_vectors_iterator(L, [1, 1], 1)
  L = integer_lattice(;gram = QQ[-1 0; 0 -1])
  @test_throws ArgumentError close_vectors(L, [1, 1], 1)
  @test_throws ArgumentError close_vectors_iterator(L, [1, 1], 1)
  L = integer_lattice(;gram = QQ[1 0; 0 1])
  @test_throws ArgumentError close_vectors(L, [1, 1, 1], 1)
  @test_throws ArgumentError close_vectors_iterator(L, [1, 1, 1], 1)
  @test_throws ArgumentError close_vectors(L, [1], 1)
  @test_throws ArgumentError close_vectors_iterator(L, [1], 1)

  L = root_lattice(:A, 2)
  @test_throws ArgumentError short_vectors(L, -1)
  @test_throws ArgumentError short_vectors(L, -1, 1)
  @test_throws ArgumentError short_vectors(L, 1 , -1)
  v = QQFieldElem[1, 1//2]
  @test_throws ArgumentError close_vectors(L, v, -1)
  Lm = rescale(L,-1)
  @test_throws ArgumentError close_vectors(Lm, v, 1)

  @testset "Closest vectors" begin
    L = integer_lattice(; gram=identity_matrix(QQ, 14))
    v = zeros(QQFieldElem, 14)
    v[1] = 1//2
    m, vs = Hecke._closest_vectors(L, v; algorithm=:embedding)
    @test m == 1//4
    @test issetequal(vs, [zeros(ZZRingElem, 14), [ZZ(1); zeros(ZZRingElem, 13)]])

    @test first(close_vectors_iterator(L, v, 14))[2] == 1//4
    @test first(close_vectors_iterator(L, v, 14; algorithm=:default))[2] == 1//4

    L = root_lattice(:A, 2)
    v = QQFieldElem[1//2, 1//3]
    m, vs = Hecke._closest_vectors(L, v)
    m_embedded, vs_embedded = Hecke._closest_vectors(L, v; algorithm=:embedding)
    @test m == m_embedded
    @test issetequal(vs, vs_embedded)
  end

  @testset "Direct Fincke-Pohst" begin
    function compare_close_vector_algorithms(L, v, args...; elem_type=ZZRingElem)
      embedded = close_vectors(L, v, args..., elem_type; algorithm = :embedding)
      embedded_iterator = collect(
        close_vectors_iterator(L, v, args..., elem_type; algorithm = :embedding))
      direct = close_vectors(L, v, args..., elem_type; algorithm = :fincke_pohst)
      direct_iterator = [deepcopy(x) for x in
        close_vectors_iterator(L, v, args..., elem_type; algorithm = :fincke_pohst)]
      @test issetequal(embedded_iterator, embedded)
      @test issetequal(direct, embedded)
      @test issetequal(direct_iterator, embedded)
      @test length(direct) == length(unique(direct))
      return direct
    end

    L = integer_lattice(gram = identity_matrix(QQ, 2))
    direct = compare_close_vector_algorithms(L, QQFieldElem[1//2, 0], QQ(3//5))
    @test issetequal(first.(direct), Vector{ZZRingElem}[[0, 0], [1, 0]])
    @test all(last(x) == 1//4 for x in direct)

    # CVP enumeration must not identify x and -x, and must include zero.
    direct = compare_close_vector_algorithms(L, QQFieldElem[0, 0], QQ(1))
    @test issetequal(first.(direct), Vector{ZZRingElem}[
      [0, 0], [1, 0], [-1, 0], [0, 1], [0, -1]])

    direct = compare_close_vector_algorithms(L, QQFieldElem[1, 0], QQ(0))
    @test direct == Tuple{Vector{ZZRingElem}, QQFieldElem}[([1, 0], 0)]

    # Exact lower bounds use ceil after denominator clearing.
    compare_close_vector_algorithms(L, QQFieldElem[1//3, -1//3], QQ(1), QQ(2))

    # Rational Gram matrix and a non-trivial LLL transformation.
    G = matrix(QQ, 3, 3, [5, -4, -3//2, -4, 6, 4, -3//2, 4, 8])
    L = integer_lattice(gram = G)
    v = QQFieldElem[1//2, -1//3, 2//5]
    direct = compare_close_vector_algorithms(L, v, QQ(15))
    V = rational_span(L)
    @test all(x -> x[2] == inner_product(V, QQFieldElem.(x[1]) - v,
                                         QQFieldElem.(x[1]) - v), direct)

    compare_close_vector_algorithms(L, v, QQ(5), QQ(10); elem_type=Int)

    direct = close_vectors(L, v, QQ(15); algorithm = :fincke_pohst, sorting=true)
    @test issorted(first.(direct))

    @test_throws ArgumentError close_vectors(L, v, QQ(1); algorithm = :unknown)
    @test_throws ArgumentError collect(
      close_vectors_iterator(L, v, QQ(1); algorithm = :unknown))
  end

  @testset "Algorithms and the zero lattice" begin
    # all algorithms agree with a brute force search; the only vector of the
    # zero lattice is at distance 0 from the empty target
    L = root_lattice(:A, 2)
    v = QQFieldElem[1//2, 0]
    V = rational_span(L)
    dist(x) = inner_product(V, QQFieldElem.(x) - v, QQFieldElem.(x) - v)
    box = [ZZRingElem[a, b] for a in -4:4 for b in -4:4]
    for (lb, ub) in [(0, 3//2), (1, 5//2)]
      expected = [(x, dist(x)) for x in box if lb <= dist(x) <= ub]
      for algorithm in (:default, :fincke_pohst, :embedding)
        @test issetequal(close_vectors(L, v, lb, ub; algorithm), expected)
        cv = [deepcopy(x) for x in
              close_vectors_iterator(L, v, lb, ub; algorithm)]
        @test issetequal(cv, expected)
      end
    end
    @test length(close_vectors(L, v, 3//2; algorithm = :default)) == 4

    L0 = integer_lattice(; gram = zero_matrix(QQ, 0, 0))
    w = QQFieldElem[]
    zero_vector = [(ZZRingElem[], QQ(0))]
    for algorithm in (:default, :fincke_pohst, :embedding)
      @test close_vectors(L0, w, 3; algorithm) == zero_vector
      @test close_vectors(L0, w, 0, 3; algorithm) == zero_vector
      @test isempty(close_vectors(L0, w, 1, 3; algorithm))
      @test collect(close_vectors_iterator(L0, w, 3; algorithm)) == zero_vector
      @test collect(close_vectors_iterator(L0, w, 0, 3; algorithm)) ==
            zero_vector
      @test isempty(collect(close_vectors_iterator(L0, w, 1, 3; algorithm)))
    end
    @test close_vectors(L0, w, 3, Int) == [(Int[], QQ(0))]
    @test_throws ArgumentError close_vectors(L0, QQFieldElem[1], 3)
  end

  # Test the legacy interface

  Q = matrix(QQ, 4,4,[1 0 0 0; 0 1 0 0; 0 0 1 0; 0 0 0 1]);
  L = matrix(QQFieldElem[1,1,1,1]);
  c = QQFieldElem(3);
  @test Hecke.closest_vectors(Q, L, c, sorting=true)[1] == [-2, -1, -1, -1]
  @test size(Hecke.closest_vectors(Q, L, c), 1) == 9
  @test Hecke.closest_vectors(Q, L, c, equal=true, sorting=true)[1] == [-2, -1, -1, -1]
end

@testset "Closest vectors, legacy interface" begin
  # all lattice points within the given distance of a column vector,
  # compared with a search in a box
  L = integer_lattice(gram = QQ[2 1; 1 2])
  G = gram_matrix(L)
  v = QQ[1//3; 1//2]
  for ub in QQ.([1//2, 1, 3])
    cv = Hecke.closest_vectors(L, v, ub)
    box = [ZZ.([x, y]) for x in -4:4 for y in -4:4]
    near = filter(box) do w
      d = matrix(QQ, 1, 2, w) - transpose(v)
      return (d * G * transpose(d))[1, 1] <= ub
    end
    @test Set(cv) == Set(near)
  end
end

@testset "Closest vectors in negative definite lattices" begin
  # the closest vectors do not change when the form is negated: half of a
  # root of A_2 lies between 0 and the root
  v = QQFieldElem[1//2, 0]
  for L in [root_lattice(:A, 2), rescale(root_lattice(:A, 2), -1)]
    m, vs = Hecke._closest_vectors(L, v)
    @test m == 1//2
    @test issetequal(vs, [ZZ.([0, 0]), ZZ.([1, 0])])
  end
end

@testset "Closest vectors in a basis which is not reduced" begin
  # the vector with the rounded coordinates has distance 18, which is more
  # than the trace of the Gram matrix; the closest vectors differ from the
  # given one by 1/2 in four coordinates and by -1/2 in the other four
  G = matrix(QQ, 8, 8, [i == j ? 2 : 1 for i in 1:8, j in 1:8])
  m, vs = Hecke._closest_vectors(integer_lattice(; gram=G), fill(QQ(1, 2), 8))
  @test m == 2 && length(vs) == 70 && allunique(vs)
  # with machine integers the same vectors are found, if they fit
  v = QQFieldElem[1//2, 1//2]
  L = integer_lattice(; gram=QQ[1 10; 10 101])
  m, vs = Hecke._closest_vectors(L, v)
  mi, ws = Hecke._closest_vectors(L, v, Int)
  @test mi == m && length(vs) == 4 && Set(ws) == Set(Vector{Int}.(vs))
  N = ZZ(2)^70
  L = integer_lattice(; gram=QQ[1 N; N N^2+1])
  @test Hecke._closest_vectors(L, v)[1] == 1//2
  @test_throws InexactError Hecke._closest_vectors(L, v, Int)
end

@testset "Closest vectors as rows" begin
  # the vectors as rows, also if their entries do not fit into machine
  # integers: half of the second basis vector `(N, 1)` of the square lattice
  L = integer_lattice(; gram=identity_matrix(ZZ, 2))
  m, vs = Hecke._closest_vectors(L, [1//2, 1//3], ZZMatrix)
  @test m == QQ(13, 36) && vs isa Vector{ZZMatrix}
  @test Set(vs) == Set([ZZ[0 0], ZZ[1 0]])
  N = ZZ(2)^64
  L = integer_lattice(; gram=ZZ[1 N; N N^2+1])
  m, vs = Hecke._closest_vectors(L, [0, 1//2], ZZMatrix)
  @test m == QQ(1, 4) && Set(vs) == Set([ZZ[div(N, 2) 0], ZZ[-div(N, 2) 1]])
  @test_throws InexactError Hecke._closest_vectors(L, [0, 1//2], Int)
  cv = Hecke._close_vectors(integer_lattice(; gram=identity_matrix(ZZ, 0)),
                            QQFieldElem[], nothing, QQ(1), ZZMatrix;
                            algorithm=:fincke_pohst)
  @test cv == [(zero_matrix(ZZ, 1, 0), QQ(0))]
end

@testset "Limit for the closest vectors" begin
  # with a limit, one vector more is returned if there are more closest
  # vectors, also if the first vectors which are found are not closest
  L = integer_lattice(; gram=identity_matrix(QQ, 4))
  v = fill(QQ(1, 2), 4)
  for (limit, k) in [(3, 4), (15, 16), (16, 16)]
    m, vs = Hecke._closest_vectors(L, v; limit)
    @test m == 1 && length(vs) == k && allunique(vs)
  end
  L = integer_lattice(; gram=QQ[1 10; 10 101])
  v = QQFieldElem[1//2, 1//2]
  m, vs = Hecke._closest_vectors(L, v)
  @test (m, vs[1:1]) == Hecke._closest_vectors(L, v; limit=0)
  L = integer_lattice(; gram=QQ[4 2; 2 4])
  @test Hecke._closest_vectors(L, QQFieldElem[-1//2, 1//3]; limit=0) ==
        (QQ(7, 9), [ZZRingElem[0, 0]])
  @test Hecke._closest_vectors(L, QQFieldElem[1, 2]; limit=0) ==
        (QQ(0), [ZZRingElem[1, 2]])
  # the coordinates of the target can be rationals and integers of Julia
  L = integer_lattice(; gram=identity_matrix(ZZ, 2))
  m, vs = Hecke._closest_vectors(L, [1//2, 1//3])
  @test m == QQ(13, 36) && Set(vs) == Set([ZZRingElem[0, 0], ZZRingElem[1, 0]])
  @test Hecke._closest_vectors(L, [1//2, 1//3]; limit=0)[1] == m
  @test Hecke._closest_vectors(L, [1, 2]) == (QQ(0), [ZZRingElem[1, 2]])
end
