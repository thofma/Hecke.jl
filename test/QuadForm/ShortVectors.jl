@testset "Short[test] vectors" begin
  D = lattice_database()
  _minima = QQFieldElem[minimum(lattice(D, i)) for i in 1:300]
  @test _minima == QQFieldElem[2, 1, 1, 1, 2, 2, 1, 2, 2, 1, 2, 3, 2, 3, 1, 2, 2, 3,
                        6, 1, 2, 1, 2, 3, 4, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2,
                        2, 1, 2, 3, 4, 2, 2, 4, 2, 4, 2, 2, 2, 4, 4, 2, 2, 4,
                        2, 3, 2, 4, 4, 6, 2, 2, 3, 1, 2, 5, 3, 4, 2, 4, 2, 2,
                        4, 4, 4, 7, 4, 2, 6, 4, 4, 4, 2, 4, 2, 4, 2, 3, 3, 2,
                        7, 2, 4, 2, 3, 2, 2, 4, 12, 2, 4, 6, 6, 8, 6, 8, 6, 6,
                        8, 6, 3, 6, 6, 4, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 2,
                        2, 4, 6, 4, 4, 10, 6, 4, 6, 4, 8, 2, 8, 2, 4, 2, 2, 2,
                        2, 4, 8, 4, 8, 3, 3, 4, 6, 6, 2, 9, 2, 4, 4, 16, 4, 4,
                        4, 3, 3, 2, 2, 10, 4, 6, 3, 2, 4, 4, 16, 4, 3, 4, 2,
                        11, 60, 2, 4, 4, 12, 4, 4, 4, 8, 4, 4, 8, 4, 2, 12, 2,
                        8, 2, 4, 6, 2, 2, 4, 2, 4, 2, 2, 2, 2, 2, 2, 15, 12, 4,
                        4, 4, 4, 4, 3, 4, 2, 13, 3, 5, 2, 4, 4, 9, 4, 4, 4, 3,
                        2, 14, 4, 4, 4, 4, 2, 4, 2, 4, 4, 4, 4, 4, 4, 7, 6, 6,
                        2, 15, 2, 3, 2, 4, 4, 4, 4, 4, 4, 4, 3, 3, 8, 6, 8, 12,
                        12, 8, 10, 6, 10, 4, 2, 16, 6, 8, 4, 4, 4, 4, 8, 6, 8,
                        4, 6, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2 ]

  _kissing = Int[kissing_number(lattice(D, i)) for i in 1:300]
  @test _kissing == [2, 2, 2, 2, 6, 6, 2, 4, 4, 4, 12, 8, 12, 8, 6, 4, 12, 8,
                     8, 6, 6, 2, 4, 4, 6, 2, 2, 2, 2, 2, 8, 2, 2, 2, 2, 4, 4,
                     4, 4, 4, 4, 6, 6, 10, 20, 10, 24, 24, 24, 8, 6, 2, 2, 4,
                     24, 4, 6, 12, 4, 12, 6, 4, 8, 8, 30, 12, 20, 30, 40, 10,
                     12, 40, 12, 6, 30, 24, 6, 42, 14, 42, 44, 42, 60, 12, 72,
                     54, 72, 20, 8, 56, 16, 84, 14, 126, 56, 126, 126, 92, 2,
                     126, 64, 60, 56, 56, 58, 56, 60, 56, 56, 56, 56, 56, 56,
                     60, 56, 56, 56, 60, 60, 60, 58, 72, 56, 56, 56, 56, 84,
                     72, 64, 68, 64, 56, 120, 16, 48, 72, 30, 72, 18, 112, 16,
                     240, 240, 240, 240, 132, 12, 150, 42, 16, 16, 120, 48,
                     48, 90, 20, 144, 18, 180, 6, 198, 272, 270, 20, 20, 30,
                     110, 22, 220, 110, 40, 180, 20, 276, 54, 336, 80, 260,
                     132, 24, 24, 220, 22, 432, 82, 438, 432, 216, 270, 420,
                     336, 336, 360, 156, 26, 12, 126, 18, 126, 60, 24, 42,
                     756, 264, 24, 264, 60, 72, 36, 36, 36, 12, 2, 756, 756,
                     648, 632, 624, 64, 84, 182, 28, 52, 52, 312, 26, 918, 2,
                     906, 890, 888, 112, 210, 30, 378, 756, 210, 1260, 364,
                     28, 252, 1242, 1248, 1422, 1228, 1212, 1210, 156, 182,
                     546, 240, 32, 240, 240, 420, 30, 1746, 1644, 2340, 1872,
                     1630, 1596, 70, 240, 600, 960, 180, 1680, 480, 1200,
                     1440, 336, 336, 720, 272, 34, 1088, 360, 240, 4320, 4320,
                     440, 420, 2400, 360, 480, 360, 480, 32, 720, 2772, 2436,
                     2448, 4320, 2982, 2402, 2364, 512, 256, 306 ]

  # Floating point bounds
  L = integer_lattice(gram = QQ[1//2 0; 0 1//3])
  v = short_vectors(L, 0.1, 0.6)
  @test length(v) == 2
  L = integer_lattice(gram = QQ[-1//2 0; 0 -1//3])
  v = short_vectors(L, 0.1, 0.6)
  @test length(v) == 2
  v = short_vectors(L, 0.4, 0.6)
  @test length(v) == 1
  @test v[1][1] == [1, 0]
  @test v[1][2] == 1//2

  L = integer_lattice(gram = QQ[1//2 0; 0 1//3])
  v = collect(short_vectors_iterator(L, 0.1, 0.6))
  @test length(v) == 2
  v = collect(short_vectors_iterator(L, 0.4, 0.6))
  @test length(v) == 1
  @test v[1][1] == [1, 0]
  @test v[1][2] == 1//2

  G = QQ[37284162112275300417246466355574714960 -13475345948269524138620045643237003610;
         -13475345948269524138620045643237003610 4870297148658720162079534168117444310]
  L = integer_lattice(;gram = G)
  @test minimum(L) == 35600528619523312710

  gram = QQ[1 0 0 1; 0 1 0 0; 0 0 1 0; 1 0 0 13//10]
  delta = 9//10
  L = integer_lattice(;gram = gram)
  sv = short_vectors_iterator(L, delta, Int)
  @test (@inferred collect(sv)) == Tuple{Vector{Int}, QQFieldElem}[([1, 0, 0, -1], 3//10)]
  sv = short_vectors_iterator(L, delta, ZZRingElem)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[([1, 0, 0, -1], 3//10)]

  L = integer_lattice(;gram = -gram)
  sv = short_vectors_iterator(L, delta, Int)
  @test (@inferred collect(sv)) == Tuple{Vector{Int}, QQFieldElem}[([1, 0, 0, -1], 3//10)]
  sv = short_vectors_iterator(L, delta, ZZRingElem)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[([1, 0, 0, -1], 3//10)]

  L = integer_lattice(;gram = identity_matrix(ZZ, 0))
  sv = short_vectors(L, 1)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[]
  sv = short_vectors_iterator(L, 1)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[]

  L = integer_lattice(;gram = identity_matrix(ZZ, 0))
  sv = short_vectors(L, 0, 1)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[]
  sv = short_vectors_iterator(L, 0, 1)
  @test (@inferred collect(sv)) == Tuple{Vector{ZZRingElem}, QQFieldElem}[]

  L = integer_lattice(;gram = identity_matrix(ZZ, 2))
  sv = @inferred shortest_vectors(L)
  @test length(sv) == 2

  # the element type of the coordinates, also for a lattice in a basis which
  # is not reduced and for a negative definite one
  B = ZZ[1 3 0; 0 1 -2; 0 0 1]
  for L in [integer_lattice(;gram = identity_matrix(ZZ, 2)), root_lattice(:E, 8),
            integer_lattice(;gram = B*gram_matrix(root_lattice(:A, 3))*transpose(B)),
            rescale(root_lattice(:D, 4), -1)]
    sv = @inferred shortest_vectors(L)
    svi = @inferred shortest_vectors(L, Int)
    @test sv isa Vector{Vector{ZZRingElem}} && svi isa Vector{Vector{Int}}
    @test sv == svi
    svr = @inferred shortest_vectors(L, ZZMatrix)
    @test svr == ZZMatrix[matrix(ZZ, 1, rank(L), v) for v in sv]
    @test all(v -> abs(inner_product(ambient_space(L), QQ.(v), QQ.(v))) == abs(minimum(L)), svi)
  end
  @test shortest_vectors(integer_lattice(;gram = identity_matrix(ZZ, 0)), Int) isa Vector{Vector{Int}}
  @test shortest_vectors(integer_lattice(;gram = identity_matrix(ZZ, 0)), ZZMatrix) isa Vector{ZZMatrix}
  @test_throws MethodError shortest_vectors(root_lattice(:E, 8), BigInt)

  # a longer vector below the enumeration bound which does not fit into
  # machine integers, while the shortest one does
  N = ZZ(typemax(Int)) + 2
  B = ZZ[1 0 0; N 1 0; -N 0 1]
  L = integer_lattice(;gram = B*ZZ[10 -5 -5; -5 10 -1; -5 -1 10]*transpose(B))
  @test shortest_vectors(L) == [ZZRingElem[1, 1, 1]]
  @test shortest_vectors(L, Int) == [[1, 1, 1]]
  # a shortest vector which does not fit
  L = integer_lattice(;gram = ZZ[2*N^2+1 2*N; 2*N 2])
  @test shortest_vectors(L) == [ZZRingElem[1, -N]]
  @test_throws InexactError shortest_vectors(L, Int)
  @test shortest_vectors(L, ZZMatrix) == [ZZ[1 -N]]
  @test Hecke._shortest_vectors_sublattice(L)[3] == [ZZ[1 -N]]
  # a reduced basis whose vectors up to the bound are not known to fit
  L = integer_lattice(;gram = diagonal_matrix(ZZ, [1, 2^62, ZZ(2)^64]))
  @test shortest_vectors(L, Int) == [[1, 0, 0]]

  # a coordinate which is the smallest machine integer: its negative does
  # not fit into machine integers
  N = ZZ(typemax(Int)) + 1
  L = integer_lattice(;gram = ZZ[2*N^2+1 2*N; 2*N 2])
  V = Hecke._short_vector_generators(L)
  @test ZZRingElem[1, -N] in V && ZZRingElem[-1, N] in V
  @test all(v -> -v in V, V)
  @test Hecke._short_vector_generators(root_lattice(:A, 2)) isa Vector{Vector{ZZRingElem}}
  # the same for a sublattice, whose vectors are mapped back without their
  # negatives
  G = QQ[1 0 1//2; 0 16*(2*N^2+1) 16*N; 1//2 16*N 33//4]
  V = Hecke._short_vector_generators(integer_lattice(;gram = G); up_to_sign = true)
  @test ZZRingElem[N, 1, -2*N] in V || ZZRingElem[-N, -1, 2*N] in V
  @test !(ZZRingElem[-N, 1, 0] in V)

  L = rescale(root_lattice(:A, 4), -1)
  @test minimum(L) == 2
  sv = short_vectors_iterator(L, 2, 3)
  for (_v, n) in sv
    v = matrix(QQ, 1, 4, _v)
    @test (v*gram_matrix(L)*transpose(v))[1] == -n
  end
end

@testset "Basis of short vectors" begin
  rng = Hecke.Random.Xoshiro(1)
  L = integer_lattice(gram = ZZ[1 0; 0 2])
  success, B = Hecke._reduce_allombert_chenevier(L, 2, 20; rng)
  @test success
  @test abs(det(B)) == 1
  @test maximum(diagonal(B * gram_matrix(L) * transpose(B))) <= 2

  # The vectors of norm at most 2 span only the first coordinate.
  L = integer_lattice(gram = ZZ[2 0; 0 3])
  success, _ = Hecke._reduce_allombert_chenevier(L, 2;
                                                  rng = Hecke.Random.Xoshiro(1))
  @test !success

  G = ZZ[1 0 0; 0 1 0; 0 0 1]
  success, B = Hecke._reduce_gram_matrix(G, 1, 100;
                                         rng = Hecke.Random.Xoshiro(1))
  @test success
  @test abs(det(B)) == 1
  @test B * G * transpose(B) == G

  L = integer_lattice(gram = identity_matrix(ZZ, 0))
  success, B = Hecke._reduce_allombert_chenevier(L, 0)
  @test !success
  @test size(B) == (0, 0)
  L = integer_lattice(gram = identity_matrix(ZZ, 2))
  success, B = Hecke._reduce_allombert_chenevier(L, 1, 0)
  @test !success
  @test size(B) == (2, 2)
  @test_throws ArgumentError Hecke._reduce_allombert_chenevier(L, -1)
  @test_throws ArgumentError Hecke._reduce_allombert_chenevier(L, 2, -1)
  L = integer_lattice(gram = ZZ[0 1; 1 0])
  @test_throws ArgumentError Hecke._reduce_allombert_chenevier(L, 2)
  G = matrix(QQ, 1, 1, [1//2])
  L = integer_lattice(gram = G)
  @test_throws ArgumentError Hecke._reduce_allombert_chenevier(L, 2)
end

@testset "Short vectors affine" begin
  B = matrix(QQ, 13, 13 ,[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1//2, 3//2, 3//2, 1//2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 0, 1, 1//2, 1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 1, 1//2, 0, 1//2, 1//2, 0, 1//2, 0, 0, 0, 0, 0, 0, 1//2, 1//2, 1, 0, 1//2, 0, 0, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 1//2, 1//2]);
  G = matrix(QQ, 13, 13 ,[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3]);
  L = integer_lattice(B, gram = G);
  v = B[1:1, :]
  vT = transpose(v)

  sva = short_vectors_affine(L, v, QQ(-2), QQ(-2))
  @test length(sva) == 492
  @test all(w -> w*G*transpose(w) == -2, sva)
  @test all(w -> w*G*vT == -2, sva)
end

@testset "Short vectors affine iterator" begin
  B = matrix(QQ, 13, 13 ,[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1//2, 3//2, 3//2, 1//2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 0, 1, 1//2, 1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 1, 1//2, 0, 1//2, 1//2, 0, 1//2, 0, 0, 0, 0, 0, 0, 1//2, 1//2, 1, 0, 1//2, 0, 0, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3//2, 1//2, 1//2]);
  G = matrix(QQ, 13, 13 ,[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3]);
  L = integer_lattice(B, gram = G);
  v = B[1:1, :]
  vT = transpose(v)
  sva = []
  for v in short_vectors_affine_iterator(L, v, QQ(-2), QQ(-2))
    push!(sva, v)
  end
  @test length(sva) == 492
  @test all(w -> w*G*transpose(w) == -2, sva)
  @test all(w -> w*G*vT == -2, sva)
end

@testset "Short vectors affine leaves the lattice untouched" begin
  # For a lattice with at most one negative square the form is negated
  # internally. That must not touch the cached Gram matrix of the lattice.
  A2 = root_lattice(:A, 2)
  G = deepcopy(gram_matrix(A2))
  v = matrix(QQ, 1, 2, [1, 0])
  sva = short_vectors_affine(A2, v, QQ(1), QQ(2))
  @test gram_matrix(A2) == G
  @test is_positive_definite(A2)
  @test length(sva) == 2
  @test all(w -> (w*G*transpose(w))[1, 1] == 2, sva)
  @test all(w -> (w*G*transpose(v))[1, 1] == 1, sva)

  svi = collect(short_vectors_affine_iterator(A2, v, QQ(1), QQ(2)))
  @test gram_matrix(A2) == G
  @test Set(svi) == Set(sva)

  @test eltype(short_vectors_affine_iterator(A2, v, QQ(1), QQ(2))) == QQMatrix
  @test eltype(short_vectors_affine_iterator(G, v, QQ(1), QQ(2))) == QQMatrix

  # hyperbolic plane: signature (1, 1), so the same branch is taken
  U = integer_lattice(gram = QQ[0 1; 1 0])
  GU = deepcopy(gram_matrix(U))
  w = matrix(QQ, 1, 2, [1, 1])
  svu = short_vectors_affine(U, w, QQ(1), QQ(0))
  @test gram_matrix(U) == GU
  @test length(svu) == 2
  @test all(x -> (x*GU*transpose(x))[1, 1] == 0, svu)
  @test all(x -> (x*GU*transpose(w))[1, 1] == 1, svu)
end

@testset "Center density" begin
  L = root_lattice(:E, 6)
  r = center_density(L)
  @test contains(parent(r)("[0.0721687836487032205 +/- 9.72e-10]"), r)

  L = root_lattice(:E, 8)
  r = density(L)
  @test contains(parent(r)("[0.253669507901048014 +/- 6.66e-10]"), r)

  L = root_lattice(:E, 7)
  r =  hermite_number(L)
  @test contains(parent(r)("[1.811447328527813353 +/- 5.13e-10]"), r)
end

@testset "Successive minima" begin
  L = integer_lattice(gram = ZZ[1 0 0; 0 2 0; 0 0 3]);
  @test successive_minima(L) == [1, 2, 3]
  s, v = successive_minima_with_vectors(L)
  @test s == [1, 2, 3]
  @test allunique(v)
  @test all(inner_product(L, v[i], v[i]) == s[i] for i in 1:length(s))

  L = integer_lattice(; gram = matrix(ZZ, [[1,0,0,0,0,0,0], [0,3,0,0,-1,-1,1], [0,0,3,1,0,1,-1], [0,0,1,3,0,1,1], [0,-1,0,0,3,1,1], [0,-1,1,1,1,3,0], [0,1,-1,1,1,0,6]]))
  s, v = successive_minima_with_vectors(L)
  @test s == [1, 3, 3, 3, 3, 3, 6]
  @test allunique(v)
  @test all(inner_product(L, v[i], v[i]) == s[i] for i in 1:length(s))

  L = integer_lattice(gram = QQ[1//2 0 0; 0 2//3 0; 0 0 3//4]);
  s, v = successive_minima_with_vectors(L)
  @test s == [1//2, 2//3, 3//4]
  @test allunique(v)
  @test all(inner_product(L, v[i], v[i]) == s[i] for i in 1:length(s))

  # Fix old wrong code
  L = integer_lattice(gram=ZZ[3 1 -1 1 1 0 -1 -1 0 -1 1 0 -1 1 0 0 -1 1 1 -1 0 0 0 0 0 0; 1 3 1 1 0 1 0 0 -1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1; -1 1 3 -1 0 0 0 1 -1 0 1 0 0 0 0 0 0 -1 -1 1 0 0 1 -1 1 1; 1 1 -1 3 1 1 -1 0 0 1 0 1 0 0 1 0 0 0 1 -1 0 1 0 1 0 0; 1 0 0 1 3 1 -1 1 1 0 0 0 -1 1 0 0 -1 1 1 -1 0 0 1 0 1 0; 0 1 0 1 1 3 1 0 1 0 0 1 0 1 0 0 0 0 0 0 1 0 0 0 0 1; -1 0 0 -1 -1 1 3 -1 1 0 -1 0 1 0 0 0 0 0 0 1 0 0 -1 0 -1 0; -1 0 1 0 1 0 -1 3 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0 1 0; 0 -1 -1 0 1 1 1 0 3 -1 -1 1 -1 1 0 -1 0 1 1 0 0 1 0 1 0 0; -1 0 0 1 0 0 0 0 -1 3 0 0 1 -1 0 0 0 0 0 0 0 0 0 0 0 0; 1 1 1 0 0 0 -1 0 -1 0 3 0 0 1 0 0 0 0 0 0 0 0 1 0 1 1; 0 0 0 1 0 1 0 0 1 0 0 3 -1 0 0 -1 0 0 0 0 0 1 0 0 0 1; -1 0 0 0 -1 0 1 0 -1 1 0 -1 3 -1 0 0 0 -1 0 0 0 0 0 0 -1 -1; 1 0 0 0 1 1 0 0 1 -1 1 0 -1 3 0 0 0 0 1 0 1 0 0 0 1 0; 0 0 0 1 0 0 0 0 0 0 0 0 0 0 3 1 1 0 0 0 -1 1 0 1 0 0; 0 0 0 0 0 0 0 0 -1 0 0 -1 0 0 1 3 0 0 0 0 0 -1 0 0 1 0; -1 0 0 0 -1 0 0 1 0 0 0 0 0 0 1 0 3 0 -1 1 0 0 0 1 0 0; 1 0 -1 0 1 0 0 0 1 0 0 0 -1 0 0 0 0 3 1 0 -1 0 0 1 0 0; 1 0 -1 1 1 0 0 0 1 0 0 0 0 1 0 0 -1 1 3 -1 0 1 0 1 0 -1; -1 0 1 -1 -1 0 1 0 0 0 0 0 0 0 0 0 1 0 -1 3 0 0 -1 0 0 1; 0 0 0 0 0 1 0 0 0 0 0 0 0 1 -1 0 0 -1 0 0 3 0 0 -1 0 0; 0 0 0 1 0 0 0 0 1 0 0 1 0 0 1 -1 0 0 1 0 0 3 0 1 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 0 0 0 0 0 0 0 -1 0 0 3 0 1 0; 0 0 -1 1 0 0 0 0 1 0 0 0 0 0 1 0 1 1 1 0 -1 1 0 3 0 0; 0 0 1 0 1 0 -1 1 0 0 1 0 -1 1 0 1 0 0 0 0 0 0 1 0 3 1; 0 1 1 0 0 1 0 0 0 0 1 1 -1 0 0 0 0 0 -1 1 0 0 0 0 1 3])
  s, v = successive_minima_with_vectors(L)
  @test length(s) == 26
  @test all(isequal(3), s)
  @test allunique(v)
  @test all(inner_product(L, v[i], v[i]) == s[i] for i in 1:length(s))
end

@testset "short vector with condition" begin
  L = [ZZ[-2 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 1; 0 -2 -1 1 -1 1 -1 -1 1 1 0 0 0 0 0 0 -1; 0 -1 -2 1 -1 1 -1 -1 1 0 0 0 0 0 0 0 0; 0 1 1 -2 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 -1 -1 0 -2 1 -1 -1 1 1 0 0 0 0 0 0 -1; 0 1 1 0 1 -2 1 1 -1 0 0 0 0 0 0 0 0; 0 -1 -1 0 -1 1 -2 -1 1 1 0 0 0 0 0 0 -1; 0 -1 -1 0 -1 1 -1 -2 1 1 0 0 0 0 0 0 -1; 0 1 1 0 1 -1 1 1 -2 0 0 0 0 0 0 0 0; -1 1 0 0 1 0 1 1 0 -4 0 0 0 0 0 0 3; 0 0 0 0 0 0 0 0 0 0 -2 -1 -1 -1 1 1 0; 0 0 0 0 0 0 0 0 0 0 -1 -2 -1 0 1 1 0; 0 0 0 0 0 0 0 0 0 0 -1 -1 -2 -1 1 1 0; 0 0 0 0 0 0 0 0 0 0 -1 0 -1 -2 1 0 0; 0 0 0 0 0 0 0 0 0 0 1 1 1 1 -2 -1 0; 0 0 0 0 0 0 0 0 0 0 1 1 1 0 -1 -2 0; 1 -1 0 0 -1 0 -1 -1 0 3 0 0 0 0 0 0 -6],
  ZZ[-2 1 -1 1 -1 1 0 0 0 1 -1 -1 -1 1 -1 1 1; 1 -2 1 -1 1 -1 0 0 0 0 0 0 1 0 0 0 0; -1 1 -2 1 -1 1 0 0 0 1 -1 -1 0 1 -1 1 1; 1 -1 1 -2 1 -1 0 0 0 -1 0 1 1 -1 1 0 -1; -1 1 -1 1 -2 1 0 0 0 1 -1 0 0 0 0 1 0; 1 -1 1 -1 1 -2 0 0 0 -1 1 0 1 0 0 -1 -1; 0 0 0 0 0 0 -2 0 0 -1 0 1 -1 -1 1 0 0; 0 0 0 0 0 0 0 -2 -1 -1 -1 0 0 0 0 -1 1; 0 0 0 0 0 0 0 -1 -2 -1 -1 0 0 0 0 -1 1; 1 0 1 -1 1 -1 -1 -1 -1 -4 0 2 -1 -2 2 -2 -1; -1 0 -1 0 -1 1 0 -1 -1 0 -4 0 0 0 0 1 1; -1 0 -1 1 0 0 1 0 0 2 0 -4 0 3 -3 1 2; -1 1 0 1 0 1 -1 0 0 -1 0 0 -4 -1 1 0 0; 1 0 1 -1 0 0 -1 0 0 -2 0 3 -1 -4 3 -1 -2; -1 0 -1 1 0 0 1 0 0 2 0 -3 1 3 -4 1 2; 1 0 1 0 1 -1 0 -1 -1 -2 1 1 0 -1 1 -4 0; 1 0 1 -1 0 -1 0 1 1 -1 1 2 0 -2 2 0 -4],
  ZZ[-2 1 0 0 0 0 0 0 0 -1 0 0 0 1 -1 1 0; 1 -2 0 0 0 0 0 0 0 1 0 0 0 0 0 -1 0; 0 0 -2 0 0 0 0 -1 1 -1 1 1 1 -1 -1 0 -1; 0 0 0 -2 -1 -1 -1 0 0 -1 0 0 0 1 -1 -1 -1; 0 0 0 -1 -2 -1 -1 0 0 0 0 0 0 1 0 -1 0; 0 0 0 -1 -1 -2 -1 0 0 -1 0 0 0 1 -1 0 -1; 0 0 0 -1 -1 -1 -2 0 0 -1 0 0 0 1 -1 -1 0; 0 0 -1 0 0 0 0 -2 1 0 1 0 1 -1 -1 0 -1; 0 0 1 0 0 0 0 1 -2 1 -1 0 -1 0 1 0 1; -1 1 -1 -1 0 -1 -1 0 1 -4 1 1 0 1 -2 0 -1; 0 0 1 0 0 0 0 1 -1 1 -2 0 -1 0 1 0 1; 0 0 1 0 0 0 0 0 0 1 0 -2 0 1 0 0 0; 0 0 1 0 0 0 0 1 -1 0 -1 0 -2 0 1 0 1; 1 0 -1 1 1 1 1 -1 0 1 0 1 0 -4 1 0 0; -1 0 -1 -1 0 -1 -1 -1 1 -2 1 0 1 1 -4 0 -2; 1 -1 0 -1 -1 0 -1 0 0 0 0 0 0 0 0 -4 0; 0 0 -1 -1 0 -1 0 -1 1 -1 1 0 1 0 -2 0 -4],
  ZZ[-2 -1 1 1 0 0 0 1 -1 1 1 1 1 1 1 1 -1; -1 -2 1 1 0 0 0 1 -1 0 0 1 0 1 1 1 0; 1 1 -2 -1 0 0 0 0 0 -1 -1 0 -1 0 0 0 1; 1 1 -1 -2 0 0 0 -1 1 0 -1 0 -1 0 0 0 1; 0 0 0 0 -2 1 1 1 -1 1 -1 -1 -1 -1 -1 -1 -1; 0 0 0 0 1 -2 -1 -1 1 -1 1 1 1 1 1 1 1; 0 0 0 0 1 -1 -2 0 0 0 1 1 1 1 1 1 1; 1 1 0 -1 1 -1 0 -4 3 0 1 -1 1 -1 -1 -1 0; -1 -1 0 1 -1 1 0 3 -4 1 -1 1 -1 0 1 1 -1; 1 0 -1 0 1 -1 0 0 1 -4 -1 0 -1 1 0 0 2; 1 0 -1 -1 -1 1 1 1 -1 -1 -4 -1 -3 -1 -1 -1 1; 1 1 0 0 -1 1 1 -1 1 0 -1 -4 -1 -2 -3 -3 -1; 1 0 -1 -1 -1 1 1 1 -1 -1 -3 -1 -4 -1 -1 -1 1; 1 1 0 0 -1 1 1 -1 0 1 -1 -2 -1 -4 -2 -2 -1; 1 1 0 0 -1 1 1 -1 1 0 -1 -3 -1 -2 -4 -3 -1; 1 1 0 0 -1 1 1 -1 1 0 -1 -3 -1 -2 -3 -4 -1; -1 0 1 1 -1 1 1 0 -1 2 1 -1 1 -1 -1 -1 -4]]
  LL = [integer_lattice(gram=-g) for g in L]
  @test length.(first.(Hecke.short_vectors_with_condition.(LL; search_fixed_vectors = false))) == [25, 42, 31, 47]

  #=
  function test_short_vectors_with_condition(L::ZZLat; search_fixed_vectors=false)
    n = rank(L)
    _V1, _grams,invariants = Hecke.short_vectors_with_condition(Int, L; search_fixed_vectors)
    V1 = [(QQ.(i[1]), QQ.(i[2])) for i in _V1]
    _V2, grams, invariants = Hecke.short_vectors_with_condition(ZZRingElem, L;
                                                                      search_fixed_vectors)
    V2 = [(QQ.(i[1]), QQ.(i[2])) for i in _V2]

    @assert grams == _grams # check consistency between methods
    @assert T==_T
    # confirm consistency of the output
    for V in [V1,V2]
      for (v, n) in V1
        @assert all(dot(v * grams[i], v) == n[i] for i in 1:length(grams))
      end
    end
    # compute the same set by filtering
    # invariants of the standard basis vectors
    target = Set((ZZRingElem[grams[i][j,j] for i in 1:length(grams)], Hecke._canonicalize!(deepcopy(T[j,:])), Hecke._canonicalize!(deepcopy(proj_root_inv[j,:]))) for j in 1:n)
    target12 = Set(i[1:2] for i in target)
    target_norms = Set(i[1] for i in target)
    target_T = Set(i[2] for i in target)
    target_proj = Set(i[3] for i in target)
    V3 = Tuple{Vector{QQFieldElem},Vector{QQFieldElem}}[]
    for (v, _) in short_vectors(L, maximum(abs.(diagonal(gram_matrix(L)))))
      v_proj = Hecke._canonicalize!(v*proj_root_inv)
      v_proj in target_proj || continue
      v_T = Hecke._canonicalize!(v*T)
      v_T in target_T || continue
      v_norms = [dot(v, g*v) for g in grams]
      v_norms in target_norms || continue
      # now the 3 invariants match individually
      # check if they match in combination.
      v_invariants = (v_norms, v_T)
      v_invariants in target12 || continue
      #v_invariants = (v_norms, v_T, v_proj)
      #v_invariants in target || continue  # this test fails because we do not filter like this ....
      push!(V3, (Hecke._canonicalize!(v), v_norms))
    end
    S1 = Set(V1)
    S2 = Set(V2)
    S3 = Set(V3)
    @test length(S1) == length(S3)
    @test S1 == S2
    @test S1 == S3
    return nothing
  end

  for l in LL[2:4] #takes a bit long for LL[1] we test it separately
    test_short_vectors_with_condition(l; search_fixed_vectors = false)
  end

  for l in LL[2:4]
    test_short_vectors_with_condition(l; search_fixed_vectors = true)
  end
  =#

  @test 25 == length(Hecke.short_vectors_with_condition(Int, LL[1]; search_fixed_vectors=false)[1])
  @test 25 == length(Hecke.short_vectors_with_condition(ZZRingElem, LL[1]; search_fixed_vectors=false)[1])

  Lbad = integer_lattice(;gram = matrix(ZZ, 17, 17, [-2 1 0 0 -1 -1 0 -1 -1 -1 -1 -1 1 0 1 0 -1; 1 -2 0 0 0 0 0 1 1 1 1 0 -1 0 -1 0 0; 0 0 -2 -1 -1 1 1 0 0 0 0 -1 1 -1 1 0 -1; 0 0 -1 -2 -1 0 1 0 0 0 0 -1 0 -1 0 0 0; -1 0 -1 -1 -4 1 0 -1 -1 -1 -1 -2 0 0 0 0 0; -1 0 1 0 1 -4 1 1 1 1 -1 -1 -1 -1 -1 1 -1; 0 0 1 1 0 1 -4 -2 -2 -2 -1 1 0 0 0 0 2; -1 1 0 0 -1 1 -2 -4 -3 -3 0 1 0 1 0 -1 0; -1 1 0 0 -1 1 -2 -3 -4 -3 -1 1 0 0 1 -1 0; -1 1 0 0 -1 1 -2 -3 -3 -4 0 1 0 1 0 -1 0; -1 1 0 0 -1 -1 -1 0 -1 0 -4 -2 0 -2 1 1 1; -1 0 -1 -1 -2 -1 1 1 1 1 -2 -4 0 -1 0 1 0; 1 -1 1 0 0 -1 0 0 0 0 0 0 -4 1 -3 0 1; 0 0 -1 -1 0 -1 0 1 0 1 -2 -1 1 -4 1 1 0; 1 -1 1 0 0 -1 0 0 1 0 1 0 -3 1 -4 0 1; 0 0 0 0 0 1 0 -1 -1 -1 1 1 0 1 0 -2 0; -1 0 -1 0 0 -1 2 0 0 0 1 0 1 0 1 0 -4]))
  @test 110 == length(Hecke.short_vectors_with_condition(ZZRingElem, rescale(Lbad, -1); search_fixed_vectors=false)[1])
  @test 110 == length(Hecke.short_vectors_with_condition(Int, rescale(Lbad, -1); search_fixed_vectors=false)[1])
  @test 70 == length(Hecke.short_vectors_with_condition(ZZRingElem, rescale(Lbad, -1); search_fixed_vectors=false, use_dual = true)[1])
  @test 70 == length(Hecke.short_vectors_with_condition(Int, rescale(Lbad, -1); search_fixed_vectors=false, use_dual = true)[1])
  #test_short_vectors_with_condition(rescale(Lbad,-1); search_fixed_vectors=true)

  let
    Ldirect = integer_lattice(gram=ZZ[2 -1 -1 -1 1 0 0 0 0 1 0 0 1 1 1 1 1 1 1; -1 2 0 0 0 0 0 0 0 -1 0 0 0 0 0 -1 0 0 -1; -1 0 2 1 -1 0 0 0 0 -1 0 0 0 0 -1 0 0 -1 -1; -1 0 1 2 -1 0 0 0 0 -1 0 0 -1 -1 -1 0 -1 -1 -1; 1 0 -1 -1 2 0 0 0 0 1 0 0 0 0 1 0 1 1 1; 0 0 0 0 0 2 0 0 0 -1 0 0 0 0 -1 1 0 -1 0; 0 0 0 0 0 0 2 1 -1 -1 1 -1 1 1 -1 1 1 1 1; 0 0 0 0 0 0 1 2 0 -1 1 0 1 0 -1 0 1 1 1; 0 0 0 0 0 0 -1 0 2 1 0 1 -1 -1 1 -1 0 0 0; 1 -1 -1 -1 1 -1 -1 -1 1 4 -1 0 -1 -1 2 -1 0 1 1; 0 0 0 0 0 0 1 1 0 -1 2 0 0 0 0 0 1 1 1; 0 0 0 0 0 0 -1 0 1 0 0 2 -1 -1 1 -1 0 0 0; 1 0 0 -1 0 0 1 1 -1 -1 0 -1 4 2 -1 1 1 1 0; 1 0 0 -1 0 0 1 0 -1 -1 0 -1 2 4 0 2 1 0 0; 1 0 -1 -1 1 -1 -1 -1 1 2 0 1 -1 0 4 -1 0 1 0; 1 -1 0 0 0 1 1 0 -1 -1 0 -1 1 2 -1 4 1 -1 1; 1 0 0 -1 1 0 1 1 0 0 1 0 1 1 0 1 4 2 2; 1 0 -1 -1 1 -1 1 1 0 1 1 0 1 0 1 -1 2 4 2; 1 -1 -1 -1 1 0 1 1 0 1 1 0 0 0 0 1 2 2 4])
    out = Hecke._short_vectors_with_condition_direct(Ldirect; search_invariant_subspace=false)
    vectors = first.(out[1])
    n = rank(Ldirect)
    @test length(vectors) >= n
    for i in 1:n
      e = zeros(Int, n)
      e[i] = 1
      @test any(v -> v == e || v == -e, vectors)
    end
  end

  # A lattice without roots.
  L = integer_lattice(;gram = matrix(ZZ, 3, 3, [3, -1, -1, -1, 3, -1, -1, -1, 3]));
  @test length(Hecke.short_vectors_with_condition(ZZRingElem, L)[1])==4
  @test length(Hecke.short_vectors_with_condition(Int, L)[1])==4

  @testset "Exact coordinate conversion" begin
    # The numerator of the change of basis can overflow Int before division.
    a = 1_750_000
    D = diagonal_matrix(ZZ, ZZ.([3, 2, 2, 3a^2 + 3]))
    B = identity_matrix(ZZ, 4)
    B[2, 1] = B[3, 2] = a
    G = B * D * transpose(B)
    L = integer_lattice(gram=G)
    vectors, _, _ = Hecke.short_vectors_with_condition(Int, L)
    exact_vectors, _, _ = Hecke.short_vectors_with_condition(ZZRingElem, L)
    @test length(vectors) == 8
    @test Set((ZZ.(v), ZZ.(norms)) for (v, norms) in vectors) == Set(exact_vectors)
    for (v, norms) in vectors
      w = matrix(ZZ, 1, 4, v)
      @test (w * G * transpose(w))[1, 1] == norms[1]
    end
  end

  # Some lattices for cheaper testing
  A = [[2 -1 0 0 0 0; -1 2 -1 0 0 0; 0 -1 2 -1 0 0; 0 0 -1 2 -1 0; 0 0 0 -1 2 0; 0 0 0 0 0 20], [2 0 0 0 -1 -1; 0 2 0 -1 0 -1; 0 0 2 -1 1 0; 0 -1 -1 4 1 2; -1 0 1 1 4 1; -1 -1 0 2 1 4], [2 -1 1 0 0 0; -1 2 -1 0 0 0; 1 -1 2 0 0 0; 0 0 0 2 0 0; 0 0 0 0 2 1; 0 0 0 0 1 8], [2 1 -1 -1 0 0; 1 2 -1 -1 0 0; -1 -1 2 1 0 0; -1 -1 1 2 0 0; 0 0 0 0 2 0; 0 0 0 0 0 12], [2 -1 0 0 0 -1; -1 2 0 0 0 0; 0 0 2 0 1 0; 0 0 0 2 1 0; 0 0 1 1 4 0; -1 0 0 0 0 4], [2 -1 1 0 -1 -1; -1 2 -1 0 1 1; 1 -1 2 0 0 0; 0 0 0 2 0 0; -1 1 0 0 4 1; -1 1 0 0 1 6], [2 -1 1 1 -1 0; -1 2 -1 -1 0 0; 1 -1 2 0 0 0; 1 -1 0 2 -1 0; -1 0 0 -1 2 0; 0 0 0 0 0 30]]
  # Genus representatives of some genus
  L = [integer_lattice(gram=matrix(QQ,6,6,i),cached=false) for i in A]
  for l in L
    #test_short_vectors_with_condition(l; search_fixed_vectors = false)
    #test_short_vectors_with_condition(l; search_fixed_vectors = true)
  end

  let # some random failure with large entries
    B = matrix(QQ, 6, 6 ,[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])
    G = matrix(QQ, 6, 6 ,[876708188094148315826780735392810, 798141405233250328867679564294410, -352823337641433300965521329447720, 326768950610851461363580717982402, -690595881941554449465975342845028, 433433545243019702766746394677218, 798141405233250328867679564294410, 867615301468758683549323652197099, -301315621373858240463110267500961, 316796431934778296047626373086339, -725765288914917260527454069649226, 505082964151083450666500945258490, -352823337641433300965521329447720, -301315621373858240463110267500961, 809946152369211852531731702980788, -343784636213856787915462553587466, 84764902049682607076640678540130, -613908853150167850995565570653796, 326768950610851461363580717982402, 316796431934778296047626373086339, -343784636213856787915462553587466, 219957919673551825679009958633894, -226934633316066727073394927118195, 298257387132139131540277459301842, -690595881941554449465975342845028, -725765288914917260527454069649226, 84764902049682607076640678540130, -226934633316066727073394927118195, 671443408734467545153681225010914, -277626128761200144008657217470664, 433433545243019702766746394677218, 505082964151083450666500945258490, -613908853150167850995565570653796, 298257387132139131540277459301842, -277626128761200144008657217470664, 640432299215298238271419741190578])
    L = integer_lattice(B, gram = G)
    @test (@inferred is_empty(short_vectors(L, 0, 1)))
  end

  let
    M = ZZ[4 0 -60216 -14470 -587467312 510068 -1020130 -10644; 0 156 60624 14568 591447624 -514884 1027068 10644; -60216 60624 3711865539 891966972 36212960649642 -31442224371 62883386274 655778277; -14470 14568 891966972 214341029 8702029887246 -7555614655 15110973998 157584524; -587467312 591447624 36212960649642 8702029887246 353293648499404986 -306750344784008 613490324132272 6397772950182; 510068 -514884 -31442224371 -7555614655 -306750344784008 266338720234 -532668417134 -5554922549; -1020130 1027068 62883386274 15110973998 613490324132272 -532668417134 1065318834358 11109658534; -10644 10644 655778277 157584524 6397772950182 -5554922549 11109658534 115856923]
    x = Hecke.__enumerate_gram(Hecke.FinckePohstInt, M, nothing, 4, ZZRingElem, identity, identity, ZZRingElem)
    @test length(x) == 8
  end

  # elementary divisors of the gluing close to 2^60: the residues modulo them
  # are computed exactly, so no basis vector is lost
  let
    h = 2^17
    A = ZZ[2300003 766668; 766668 2300006]
    B = ZZ[2300009 766671; 766671 2300014]
    G = diagonal_matrix(h * A, (h + 1) * B)
    D = diagonal_matrix(ZZ, [-1, 1, 1, 1])
    L1 = integer_lattice(; gram = lll_gram(G))
    L2 = integer_lattice(; gram = lll_gram(D * G * D))
    fl, out1, out2 = Hecke.short_vectors_with_condition(Int, L1, L2)
    @test fl
    for V in (first.(out1[1]), first.(out2[1]))
      @test all(i -> any(v -> count(!iszero, v) == 1 && abs(v[i]) == 1, V), 1:4)
    end
    @test is_isometric(L1, L2)
  end
end

@testset "Projections to orthogonal summands" begin
  # the bases of the projections, their Gram matrices and the forms of the
  # projections satisfy the identities which define them
  for G in [QQ[2 1 1; 1 2 1; 1 1 6], QQ[2 1; 1 2], QQ[3 0 0; 0 1 0; 0 0 2]]
    L = integer_lattice(; gram=G)
    S = Hecke._successive_sublattices(L)
    projL, projL_gram, ranges, denoms, _, Binv, grams = Hecke._grams_proj(L, S)
    @test isone(reduce(vcat, projL)*Binv)
    @test sum(QQ(1, denoms[i])*change_base_ring(QQ, grams[i])
              for i in 1:length(S)) == G
    for i in 1:length(S)
      @test denoms[i]*projL[i]*G*transpose(projL[i]) == projL_gram[i]
      C = Binv[:, ranges[i]]
      @test C*projL_gram[i]*transpose(C) == grams[i]
    end
  end
end

@testset "Theta series" begin
  # Classical formulas (Conway-Sloane, Chapter 2, Section 2.3, and Chapter 4),
  # the vectors counted by short_vectors, and the input checks
  E8 = root_lattice(:E, 8)
  t = theta_series(E8, 12)
  @test precision(t) == 13
  @test coeff(t, 0) == 1
  @test all(1:12) do k
    coeff(t, k) == (isodd(k) ? 0 : 240 * divisor_sigma(div(k, 2), 3))
  end

  # Jacobi's four-square theorem
  Z4 = integer_lattice(gram = identity_matrix(QQ, 4))
  t = theta_series(Z4, 20)
  @test all(1:20) do k
    coeff(t, k) == 8 * sum(d for d in divisors(k) if !is_divisible_by(d, 4))
  end

  # A2: the norm 2k is represented 6 * sum_{d | k} (d/3) times
  A2 = root_lattice(:A, 2)
  t = theta_series(A2, 20)
  @test precision(t) == 21
  @test [coeff(t, k) for k in 0:20] ==
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 6, 0, 0]
  @test all(1:10) do k
    coeff(t, 2 * k) == 6 * sum(jacobi_symbol(d, 3) for d in divisors(k))
  end
  @test parent(t) === parent(theta_series(Z4, 20))

  # negative definite, and a badly reduced basis of Z^2
  @test theta_series(rescale(A2, -1), 20) == t
  Z2 = lattice(quadratic_space(QQ, 2), matrix(QQ, 2, 2, [1, 0, ZZ(10)^20, 1]))
  I2 = integer_lattice(gram = identity_matrix(QQ, 2))
  @test theta_series(Z2, 5) == theta_series(I2, 5)

  # rank 0, precision 0, and integral norm with half-integral scale
  Z0 = integer_lattice(gram = zero_matrix(QQ, 0, 0))
  t = theta_series(Z0, 3)
  @test precision(t) == 4 && [coeff(t, k) for k in 0:3] == [1, 0, 0, 0]
  t = theta_series(A2, 0)
  @test precision(t) == 1 && coeff(t, 0) == 1
  t = theta_series(rescale(A2, 1//2), 3)
  @test [coeff(t, k) for k in 0:3] == [1, 6, 0, 6]

  # against short_vectors and kissing_number on lattices of the database
  D = lattice_database()
  for i in 1:60
    L = lattice(D, i)
    is_integral(norm(L)) || continue
    n = Int(minimum(L)) + 3
    t = theta_series(L, n)
    sv = short_vectors(L, n)
    @test all(k -> coeff(t, k) == 2 * count(v -> v[2] == k, sv), 1:n)
    @test coeff(t, Int(minimum(L))) == kissing_number(L)
    @test Hecke._theta_series(L, n) == [count(v -> v[2] == k, sv) for k in 1:n]
  end

  @test_throws ArgumentError theta_series(hyperbolic_plane_lattice(), 3)
  @test_throws ArgumentError theta_series(rescale(A2, 1//4), 3)
  @test_throws ArgumentError theta_series(A2, -1)
end

@testset "Growing subspaces" begin
  # which vectors enlarge the span is decided over the rationals, also if
  # they are dependent modulo the primes which are used
  p = Hecke.GROWING_SUBSPACE_PRIME
  @test is_prime(p) && p == next_prime(2^25)
  J = Hecke.GrowingSubspace(1:2)
  @test Hecke.add_generator!(J, [1, p - 1])
  @test Hecke.add_generator!(J, [p - 1, 1])
  @test rank(J) == 2
  K = Hecke.GrowingSubspace(1:2; exact = false)
  @test Hecke.add_generator!(K, [1, p - 1])
  @test !Hecke.add_generator!(K, [p - 1, 1])

  # a set which is invariant under the swap of the coordinates and has rank
  # one modulo a prime of 64 bits: no line is reported as invariant
  q = next_prime(UInt(2) << 62)
  a = 2^62
  b = Int(q - UInt(a))
  S = [[a, b], [b, a], [-a, -b], [-b, -a]]
  subspaces, lines = Hecke._search_invariant_subspaces(Dict(0 => S), 1:2)
  @test isempty(subspaces) && nrows(lines) == 0

  # a multiple of a generator is not new, entries are taken from the range,
  # and the generators are kept
  J = Hecke.GrowingSubspace(3:4)
  @test Hecke.add_generator!(J, ZZRingElem[5, 5, 2, 0], 2)
  @test !Hecke.add_generator!(J, ZZRingElem[7, 7, 1, 0], 2)
  @test Hecke.add_generator!(J, [0, 0, 3, 4], 2)
  @test !Hecke.add_generator!(J, [0, 0, 1, 1], 2)
  @test Hecke._generators_matrix(J) == ZZ[2 0; 3 4]
  @test rank(empty!(J)) == 0 && Hecke.add_generator!(J, [1, 1])

  # a degree above 1024, where the residues are reduced on the way
  n = 1100
  J = Hecke.GrowingSubspace(1:n; exact = false)
  unit(i) = Int[j == i ? 1 : 0 for j in 1:n]
  @test all(i -> Hecke.add_generator!(J, unit(i) + unit(i + 1)), 1:(n - 1))
  @test !Hecke.add_generator!(J, unit(1) + unit(n))
  @test Hecke.add_generator!(J, unit(1))
  @test rank(J) == n

  # the rank is the rank over the rationals
  for (n, c) in [(3, 2), (5, 3), (6, 10^6), (4, 2^40)]
    vectors = [rand(-c:c, n) for _ in 1:8]
    push!(vectors, 2 * vectors[1], vectors[1] + vectors[2])
    J = Hecke.GrowingSubspace(1:n)
    kept = [v for v in vectors if Hecke.add_generator!(J, v)]
    @test rank(J) == length(kept) == rank(matrix(QQ, length(kept), n,
                                                 reduce(vcat, kept)))
    @test rank(J) == rank(matrix(QQ, length(vectors), n,
                                 reduce(vcat, vectors)))
  end
end

@testset "Short vectors corner cases" begin
  # rank zero and negative definite lattices; the counts are compared with
  # the theta series 1 + 6q + 6q^3 + 6q^4 + ... of A2
  L0 = integer_lattice(; gram = zero_matrix(QQ, 0, 0))
  @test kissing_number(L0) == 0
  s, v = successive_minima_with_vectors(L0)
  @test isempty(s) && isempty(v)
  @test isempty(short_vectors(L0, 3))
  @test isempty(collect(short_vectors_iterator(L0, 1, 3)))

  A2m = rescale(root_lattice(:A, 2), -1)
  G = gram_matrix(A2m)
  for sv in (short_vectors(A2m, 8), collect(short_vectors_iterator(A2m, 8)),
             short_vectors(A2m, 1, 8, Int))
    @test [count(x -> x[2] == n, sv) for n in 2:2:8] == [3, 0, 3, 3]
    @test all(sv) do (x, n)
      w = matrix(QQ, 1, 2, x)
      return (w * G * transpose(w))[1, 1] == -n
    end
  end

  # all successive minima are attained by shortest vectors, but the basis
  # 2e1 + e2, e1 of A2 does not consist of them
  L = integer_lattice(; gram = ZZ[6 3; 3 2])
  s, v = successive_minima_with_vectors(L)
  @test s == [2, 2]
  @test rank(matrix(ZZ, v)) == 2
  @test all(x -> inner_product(ambient_space(L), QQ.(x), QQ.(x)) == 2, v)

  # the face centered cubic packing has density pi/sqrt(18)
  RR = real_field()
  @test overlaps(density(root_lattice(:A, 3)), RR(pi) / sqrt(RR(18)))
end

@testset "Quadratic triples" begin
  # the solutions of v*Q*v^T + 2*v*b + c <= 0 are compared with a brute
  # force search, their distance to -Q^-1*b with a direct computation
  Q = ZZ[2 1; 1 4]
  b = ZZ[1; 3]
  q(x, y) = 2 * x^2 + 2 * x * y + 4 * y^2 + 2 * (x + 3 * y)
  QQQ = change_base_ring(QQ, Q)
  p = -solve(QQQ, change_base_ring(QQ, b); side = :right)
  function dist(v)
    w = matrix(QQ, 2, 1, v) - p
    return (transpose(w) * QQQ * w)[1, 1]
  end
  box = [(x, y) for x in -9:9 for y in -9:9]
  for c in (-1, 2, 100)
    sol = enumerate_quadratic_triples(Q, b, c)
    @test issetequal(first.(sol),
                     [ZZRingElem[x, y] for (x, y) in box if q(x, y) + c <= 0])
    @test all(x -> x[2] == dist(x[1]), sol)
    @test issetequal(sol, enumerate_quadratic_triples(
                            QQQ, change_base_ring(QQ, b), QQ(c)))
    sol = enumerate_quadratic_triples(Q, b, c; equal = true)
    @test issetequal(first.(sol),
                     [ZZRingElem[x, y] for (x, y) in box if q(x, y) + c == 0])
  end
  @test length(enumerate_quadratic_triples(Q, b, -1)) == 5
  @test isempty(enumerate_quadratic_triples(Q, b, 100))
  @test_throws ErrorException enumerate_quadratic_triples(Q, b, 1;
                                                          algorithm = :foo)
end

@testset "Short vectors affine for Gram matrices" begin
  # x = (a, b, c) in U + A1(-1) with x.v = a + b = 1 and x^2 = 2ab - 2c^2 = -2
  # forces ab = c^2 - 1 <= 1/4, so c = +-1 and {a, b} = {0, 1}
  G = ZZ[0 1 0; 1 0 0; 0 0 -2]
  v = ZZ[1 1 0]
  expected = [ZZ[1 0 1], ZZ[1 0 -1], ZZ[0 1 1], ZZ[0 1 -1]]
  sol = short_vectors_affine(G, v, 1, -2)
  @test issetequal(sol, expected)
  @test issetequal(collect(short_vectors_affine_iterator(G, v, 1, -2)),
                   expected)
  GQ = change_base_ring(QQ, G)
  vQ = change_base_ring(QQ, v)
  @test issetequal(short_vectors_affine(GQ, vQ, 1, -2),
                   [change_base_ring(QQ, x) for x in expected])
  # 2(a + b) = 1 has no integral solution
  @test isempty(short_vectors_affine(G, 2 * v, 1, -2))
  @test isempty(short_vectors_affine(G, v, 1, -3))
end

@testset "Vectors of square and divisibility, brute force" begin
  # compared with filtering the short vectors by their divisibility, also
  # for non-integral squares and divisibilities and for negative squares
  function brute(L, n, d)
    res = Set{QQMatrix}[]
    for (v, _) in short_vectors(L, QQ(abs(n)), QQ(abs(n)))
      w = matrix(QQ, 1, rank(L), v)
      if is_integral(divisibility(L, w * basis_matrix(L)) // d)
        push!(res, Set([w, -w]))
      end
    end
    return res
  end
  up_to_sign(l) = [Set([v[1], -v[1]]) for v in l]

  L = integer_lattice(; gram = QQ[2 1; 1 4])
  Lh = rescale(L, 1//2)
  Lm = rescale(L, -1)
  for (M, n, d) in [(L, 8, 2), (L, 8, 1), (L, 2, 1), (L, 2, 2),
                    (Lh, 1//2, 1//2), (Lh, 1, 1//2), (Lh, 7//2, 1//2),
                    (Lh, 4, 1), (Lh, 4, 1//2), (Lh, 2, 1//2), (Lm, -8, 2),
                    (Lm, 8, 2), (Lm, -4, 1)]
    l = vectors_of_square_and_divisibility(M, n, d)
    @test issetequal(up_to_sign(l), brute(M, n, d))
    @test all(x -> x[2] == abs(n), l)
    GM = gram_matrix(ambient_space(M))
    @test all(l) do (v, _, dv)
      return abs((v * GM * transpose(v))[1, 1]) == abs(n) &&
             dv == divisibility(M, v)
    end
    l2 = vectors_of_square_and_divisibility(M, Dict(d => [n]))
    @test issetequal(up_to_sign(l2), brute(M, n, d))
    @test all(x -> x[3] == divisibility(M, x[1] * basis_matrix(M)), l2)
    l3 = vectors_of_square_and_divisibility(M, [(n, d)])
    @test issetequal(up_to_sign(l3), up_to_sign(l2))
  end
  @test length(vectors_of_square_and_divisibility(L, 8, 2)) == 1
  @test length(vectors_of_square_and_divisibility(Lh, 2, 1//2)) == 2
  # the default divisibility is the scale
  @test vectors_of_square_and_divisibility(Lh, 2) ==
        vectors_of_square_and_divisibility(Lh, 2, 1//2)
  l = vectors_of_square_and_divisibility(Lh, Dict(1//2 => [1, 2], 1 => [4]))
  @test [(x[2], x[3]) for x in l] == [(1, 1//2), (2, 1//2), (2, 1//2), (4, 1)]

  # a sublattice and the three coordinate systems
  E6 = root_lattice(:E, 6)
  A2 = lattice_in_same_ambient_space(E6, basis_matrix(E6)[1:2, :])
  C = orthogonal_submodule(E6, A2)
  lS = vectors_of_square_and_divisibility(E6, C, 12, 3)
  lL = vectors_of_square_and_divisibility(E6, C, 12, 3;
                                          coordinates_representation = :L)
  la = vectors_of_square_and_divisibility(E6, C, 12, 3;
                                          coordinates_representation = :ambient)
  @test length(lS) == 9
  @test all(x -> is_one(denominator(x[1])), lS)
  @test [x[1] * basis_matrix(C) for x in lS] == first.(la) == first.(lL)
  for (v, n, d) in la
    @test (v * gram_matrix(E6) * transpose(v))[1, 1] == n == 12
    @test divisibility(E6, v) == d == 3
  end
  for kw in [(; coordinates_representation = :S),
             (; coordinates_representation = :L),
             (; coordinates_representation = :ambient)]
    l = vectors_of_square_and_divisibility(E6, C, Dict(3 => [12]); kw...)
    @test l == vectors_of_square_and_divisibility(E6, C, 12, 3; kw...)
  end

  H = hyperbolic_plane_lattice()
  A1 = root_lattice(:A, 1)
  @test_throws ArgumentError vectors_of_square_and_divisibility(H, 2)
  @test_throws ArgumentError vectors_of_square_and_divisibility(H, H, 2)
  @test_throws ArgumentError vectors_of_square_and_divisibility(H, [(2, 1)])
  @test_throws ArgumentError vectors_of_square_and_divisibility(H, H, [(2, 1)])
  @test_throws ArgumentError vectors_of_square_and_divisibility(H,
                                                                Dict(1 => [2]))
  @test_throws ArgumentError vectors_of_square_and_divisibility(H, H,
                                                                Dict(1 => [2]))
  @test_throws ArgumentError vectors_of_square_and_divisibility(L, A1, 2)
  @test_throws ArgumentError vectors_of_square_and_divisibility(L, A1, [(2, 1)])
  @test_throws ArgumentError vectors_of_square_and_divisibility(L, A1,
                                                                Dict(1 => [2]))
  @test_throws ArgumentError vectors_of_square_and_divisibility(L, 0)
  @test_throws ArgumentError vectors_of_square_and_divisibility(L, 2, 0)
  @test_throws ArgumentError vectors_of_square_and_divisibility(L,
                                                                Dict(0 => [2]))
  @test_throws ArgumentError vectors_of_square_and_divisibility(L,
                                                                Dict(1 => [0]))
  @test_throws ErrorException vectors_of_square_and_divisibility(
    L, 2; coordinates_representation = :foo)
  @test_throws ErrorException vectors_of_square_and_divisibility(
    L, Dict(1 => [2]); coordinates_representation = :foo)
end

@testset "Automorphisms and the targeted enumeration" begin
  # O(A2 (x) E_n) has order |O(A2)| |O(E_n)| / 2, whatever the options of
  # the enumeration of the vectors which look like basis vectors
  A2 = gram_matrix(root_lattice(:A, 2))
  options = [(;), (; search_invariant_subspace = true),
             (; search_invariant_subspace = true, search_fixed_vectors = false)]
  for (n, o) in [(6, 51840 * 2), (7, 2903040)]
    G = kronecker_product(A2, gram_matrix(root_lattice(:E, n)))
    for kw in options
      L = integer_lattice(; gram = G, cached = false)
      gens = automorphism_group_generators(L; kw...)
      @test all(g -> g * G * transpose(g) == G, gens)
      @test automorphism_group_order(L) == 6 * o
    end
  end

  # Let M = A2 (x) E6, w of norm 33 and u = g + w/3 with g = omega (x) e in
  # the dual of M, for a minimal vector omega of the dual of A2 and a root e.
  # Then K = M + ZZ w + ZZ u has minimum 4 attained on M only, and O(K) is the
  # stabilizer of the class of u in O(M) x O(ZZ w), which consists of the
  # (a (x) b, +-1) with b(e) = +-e modulo sign, of order 12 * 2880 / 2.
  # The vectors like u span an invariant plane in the sublattice N + M
  # spanned by the minimal vectors of L = N + K, where N = [4 1; 1 4].
  N = QQ[4 1; 1 4]
  M = kronecker_product(A2, gram_matrix(root_lattice(:E, 6)))
  B = identity_matrix(QQ, 15)
  B[15, 3] = 2//3
  B[15, 9] = 1//3
  B[15, 15] = 1//3
  G = B * block_diagonal_matrix([N, M, QQ[33;]]) * transpose(B)
  @test minimum(integer_lattice(; gram = G)) == 4
  for kw in options
    L = integer_lattice(; gram = G, cached = false)
    gens = automorphism_group_generators(L; kw...)
    @test all(g -> g * G * transpose(g) == G, gens)
    @test automorphism_group_order(L) == 4 * 17280
  end

  # A2 + A2(2) has the automorphism group O(A2) x O(A2)
  G = ZZ[2 1 0 0; 1 2 0 0; 0 0 4 2; 0 0 2 4]
  options = [(;), (; short_vectors_direct = true),
             (; short_vectors_direct = true, search_fixed_vectors = false),
             (; short_vectors_direct = true, search_invariant_subspace = true),
             (; use_dual = true),
             (; use_dual = true, search_fixed_vectors = false)]
  for kw in options
    L = integer_lattice(; gram = G, cached = false)
    gens = automorphism_group_generators(L; kw...)
    @test all(g -> g * G * transpose(g) == G, gens)
    @test automorphism_group_order(L) == 144
  end
end

@testset "Short vectors with condition, root part first" begin
  # The vectors have the stated norms for all forms, the first form is the
  # Gram matrix, and the basis vectors are among them up to sign.
  for g in [ZZ[2 -1 0 0; -1 2 0 0; 0 0 2 1; 0 0 1 6],
            ZZ[2 -1 0; -1 2 -1; 0 -1 4]]
    L = integer_lattice(gram = g)
    n = rank(L)
    for sort in (:rank, :root), T in (Int, ZZRingElem)
      V, grams, _ = Hecke.short_vectors_with_condition(T, L; sort)
      @test grams[1] == g
      @test all(V) do (v, nrms)
        w = matrix(ZZ, 1, n, v)
        all((w * grams[i] * transpose(w))[1, 1] == nrms[i]
            for i in 1:length(grams))
      end
      for i in 1:n
        e = zeros(T, n)
        e[i] = 1
        @test any(x -> x[1] == e || x[1] == -e, V)
      end
    end
  end
end
