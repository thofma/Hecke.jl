function _random_invertible_matrix(n, B)
  A = identity_matrix(ZZ, n)
  if n == 1
    return A
  end
  for k in 1:10
    i = rand(1:(n - 1))
    j = rand((i + 1):n)
    A[i, j] += rand(B)
  end
  @assert det(A) == 1
  C = identity_matrix(ZZ, n)
  for k in 1:10
    i = rand(1:(n - 1))
    j = rand((i + 1):n)
    C[i, j] += rand(B)
  end
  @assert det(C) == 1
  return transpose(C) * A
end

const lattices_and_aut_order = [
(([[2]]), 2),
# 2
(([[1, 0], [0, 2]]), 4),
(([[2, -1], [-1, 2]]), 12),
# 3
(([[2, 1, 0],
   [1, 2, 0],
   [0, 0, 26]]), 24),
# 4
(([[1, 0, 0, 0],
   [0, 2, -1, 1],
   [0, -1, 3, -1],
   [0, 1, -1, 3]]), 16),
# 5
(([[2, 1, 1, 1, -1],
   [1, 2, 1, 1, 0],
   [1, 1, 2, 1, -1],
   [1, 1, 1, 2, -1],
   [-1, 0, -1, -1, 2]]), 3840),
(([[1, 0, 0, 0, 0],
   [0, 1, 0, 0, 0],
   [0, 0, 1, 0, 0],
   [0, 0, 0, 2, 1],
   [0, 0, 0, 1, 3]]), 192),
# 6
(([[2, -1, 0, 0, 0, 0],
   [-1, 2, -1, 0, 0, 0],
   [0, -1, 2, -1, 0, -1],
   [0, 0, -1, 2, -1, 0],
   [0, 0, 0, -1, 2, 0],
   [0, 0, -1, 0, 0, 2]]), 103680),
# 6
(([[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 2, 1, 0, 1],
   [0, 0, 1, 3, 1, 1],
   [0, 0, 0, 1, 2, 1],
   [0, 0, 1, 1, 1, 3]]), 512),
#(([[8, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 2, 4, 2, 2, 2, 4, 2, 2, 2, 0, 0, 0, -3],
#   [4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 0, 0, -1],
#   [4, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 0, 0, -1],
#   [4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 0, 0, -1],
#   [4, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, -1],
#   [4, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 0, 0, 0, -1],
#   [4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0, 0, -1],
#   [2, 2, 2, 2, 2, 2, 2, 4, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 0, 0, 1],
#   [4, 2, 2, 2, 2, 2, 2, 1, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, -1],
#   [4, 2, 2, 2, 2, 2, 2, 1, 2, 4, 2, 2, 2, 2, 1, 1, 2, 2, 1, 1, 0, 1, 0, -1],
#   [4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 1, -1],
#   [2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 1],
#   [4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, -1],
#   [2, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1, 2, 2, 4, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1],
#   [2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 4, 2, 1, 2, 2, 2, 2, 1, 2, 1],
#   [2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 4, 1, 2, 2, 2, 2, 1, 1, 1],
#   [4, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 4, 2, 2, 2, 1, 1, 1, -1],
#   [2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 1, 1],
#   [2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 1],
#   [2, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 4, 2, 1, 1, 1],
#   [0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 2, 2, 2, 1, 2, 2, 2, 4, 2, 2, 2],
#   [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2, 4, 2, 2],
#   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 4, 2],
#   [-3, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 2,
#    2, 2, 4]]), 8315553613086720000),
(([[2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]]), 711374856192000)]

function test_automorphisms(L, G, ambient_representation)
  if ambient_representation
    @test all(g * gram_matrix(ambient_space(L)) * transpose(g)  == gram_matrix(ambient_space(L)) for g in G)
  else
    @test all(g * gram_matrix(L) * transpose(g) == gram_matrix(L) for g in G)
  end
end

@testset "Zlattices" begin

  # Creation

  G = matrix(QQ, 2, 2, [2, 1, 1, 2])
  B = matrix(ZZ, 1, 2, [1, 0])
  @test (@inferred integer_lattice(B ;gram = G)) isa ZZLat
  @test (@inferred integer_lattice(B)) isa ZZLat
  B = matrix(QQ, 1, 2, [1, 0])
  @test (@inferred integer_lattice(B ;gram = G)) isa ZZLat
  @test (@inferred integer_lattice(B)) isa ZZLat
  @test (@inferred integer_lattice(B; gram = G, check=false)) isa ZZLat
  @test (@inferred integer_lattice(gram = G, check=false)) isa ZZLat
  @test_throws ArgumentError integer_lattice(gram = B)

  V = quadratic_space(QQ, G)
  B = matrix(ZZ, 1, 2, [1, 0])
  @test (@inferred lattice(V, B)) isa ZZLat
  Lr1 = lattice(V, B)
  B = matrix(QQ, 1, 2, [1, 0])
  @test (@inferred lattice(V, B)) isa ZZLat

  B = matrix(GF(2), 1, 2, [1, 0])
  @test_throws MethodError lattice(V, B)

  B = matrix(QQ, 1, 2, [1, 0])
  Lr1 = lattice(V, B)
  B = matrix(ZZ, 2, 2, [2, 0, 0, 2])
  Lr2 = lattice(V, B)
  B = matrix(ZZ, 0, 2, [])
  Lr0 = lattice(V, B)

  @test (@inferred base_ring(Lr0)) isa ZZRing

  @test !(@inferred is_sublattice(Lr2, Lr1))
  M = integer_lattice(;gram = QQ[2 2; 2 2])
  @test !(@inferred is_sublattice(Lr0, M))
  @test is_sublattice(Lr2, Lr0)
  @test is_sublattice(Lr1, lattice(V, QQ[2 0;]))

  fl, rels = @inferred is_sublattice_with_relations(Lr1, lattice(V, QQ[2 0;]))
  @test fl
  @test rels == QQ[2;]

  # lattices of rank 0

  B = matrix(QQ, 0, 2, [])
  @test (@inferred lattice(V, B)) isa ZZLat

  # Gram matrix

  @test zero_matrix(QQ, 0, 0) == @inferred gram_matrix(Lr0)
  @test zero_matrix(QQ, 0, 0) == @inferred gram_matrix_of_rational_span(Lr0)

  @test matrix(QQ, 1, 1, [2]) == @inferred gram_matrix(Lr1)
  @test matrix(QQ, 1, 1, [2]) == @inferred gram_matrix_of_rational_span(Lr1)

  B = matrix(ZZ, 2, 2, [2, 0, 0, 2])
  L = lattice(V, B)
  @test matrix(QQ, 2, 2, [8, 4, 4, 8]) == @inferred gram_matrix(Lr2)
  @test matrix(QQ, 2, 2, [8, 4, 4, 8]) == @inferred gram_matrix(Lr2)

  # rational span

  for L in [Lr0, Lr1, Lr2]
    V = @inferred rational_span(L)
    @test gram_matrix(V) == gram_matrix(L)
  end

  # direct sum

  for L in [Lr0, Lr1, Lr2]
    for LL in [Lr0, Lr1, Lr2]
      LLL, = @inferred direct_product(L, LL)
      @test gram_matrix(LLL) == diagonal_matrix(gram_matrix(L), gram_matrix(LL))
    end
  end

  # printing

  s = sprint(show, "text/plain", Lr0)
  @test occursin("lattice", s)

  # root lattice recognition

  L = integer_lattice(gram=ZZ[4;])
  LL, inj = direct_sum(L,L)
  i, j = inj
  @test LL == i(L)+j(L)
  @test L == preimage(i, LL)
  R = @inferred root_sublattice(L)
  @test 0 == rank(R)
  L = root_lattice(:A,2)
  R = lattice(ambient_space(L),basis_matrix(L)[1:1,:])
  @test rank(root_sublattice(R))==1

  L = biproduct(root_lattice(:A,2),root_lattice(:D,4))[1]
  R = root_lattice_recognition(L)
  @test length(R[1]) == 2
  @test R[1] == Tuple{Symbol, Int}[(:A, 2), (:D, 4)]
  R = root_lattice_recognition_fundamental(L)
  @test gram_matrix(R[3][1])==gram_matrix(root_lattice(R[2][1]...))


  B = matrix(QQ, 6, 6 ,[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]);
  G = matrix(QQ, 6, 6 ,[3, 1, -1, 1, 0, 0, 1, 3, 1, 1, 1, 1, -1, 1, 3, 0, 0, 1, 1, 1, 0, 4, 2, 2, 0, 1, 0, 2, 4, 2, 0, 1, 1, 2, 2, 4]);
  L = integer_lattice(B, gram = G);
  R = root_lattice_recognition(L)
  @test (isempty(R[1]) && isempty(R[2]))

  B = matrix(QQ, 19, 20 ,[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
  G = matrix(QQ, 20, 20 ,[-2, 0, 1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -4, 0, 0, 0, -1, -1, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -2, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, -1, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 1, 1, 0, -1, -1, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, 1, -1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -2, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, -2, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, -1, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, -1, 0, -1, -1, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]);
  rsL = integer_lattice(B, gram = G);
  @test length(root_lattice_recognition(rsL)[1]) == 4
  rsLp = rescale(rsL,-1)

  B = matrix(QQ, 4, 4 ,[1, 0, 0, 0, 0, 3, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1]);
  G = matrix(QQ, 4, 4 ,[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 10]);
  L = integer_lattice(B, gram = G);

  ADE, _ = root_lattice_recognition(L)
  @test length(ADE) == 2
  @test all(R -> R[2] == 1, ADE)

  let
    L = integer_lattice(gram = ZZ[1 0 0; 0 2 0; 0 0 3]);
    @test hnf(basis_matrix(root_sublattice(L))) == ZZ[1 0 0; 0 1 0]
    @test basis_matrix(root_sublattice(L; length = [2])) == ZZ[0 1 0]
    @test basis_matrix(root_sublattice(L; length = [1])) == ZZ[1 0 0]
  end

  # isometry testing
  C1 = root_lattice(:A, 2)
  C1m = rescale(C1,-1)
  @test is_isometric(C1m, C1m)
  L1 = integer_lattice(gram=QQ[126 16; 16 4])
  L2 = integer_lattice(gram=QQ[14 2; 2 18])
  @test genus(L1)==genus(L2)
  @test !is_isometric(L1,L2)

  # automorphisms
  C2 = (1//3)*C1

  for (m, o) in lattices_and_aut_order
    n = length(m[1])
    G = matrix(ZZ, n, n, reduce(vcat, m))
    L = integer_lattice(gram = G)
    Ge = automorphism_group_generators(L, ambient_representation = true)
    test_automorphisms(L, Ge, true)
    Ge = automorphism_group_generators(L, ambient_representation = false)
    test_automorphisms(L, Ge, false)
    @test automorphism_group_order(L) == o

    # L as a non-full lattice
    for C in [C1,C2]
      if rank(L) > 4 # small examples suffice
        continue
      end
      C1L, inj = direct_sum(C1, L)
      f = inj[2]
      V = ambient_space(C1L)
      imL = lattice(V, f.matrix)
      Ge = automorphism_group_generators(imL, ambient_representation = true)
      test_automorphisms(imL, Ge, true)
      Ge = automorphism_group_generators(imL, ambient_representation = false)
      test_automorphisms(imL, Ge, false)
      @test automorphism_group_order(L) == o
      @test is_isometric_with_isometry(imL, imL)[1]
    end
  end

  D = lattice_database()
  l = number_of_lattices(D)
  for i in 1:min(l, 200)
    L = lattice(D, i)
    L = integer_lattice(gram = gram_matrix(L)) # to avoid caching
    Ge = automorphism_group_generators(L, ambient_representation = true)
    test_automorphisms(L, Ge, true)
    Ge = automorphism_group_generators(L, ambient_representation = false)
    test_automorphisms(L, Ge, false)
    @test automorphism_group_order(L) == lattice_automorphism_group_order(D, i)
  end

  # Force using ZZRingElem's
  L = lattice(D, 75)
  Hecke.assert_has_automorphisms(L, try_small = false)
  test_automorphisms(L, L.automorphism_group_generators, true)
  @test L.automorphism_group_order == lattice_automorphism_group_order(D, 75)

  # Call the Bacher polynomials
  for i in [ 1, 101, 113 ] # triggering different checks in the Bacher polynomials
    L = integer_lattice(gram = gram_matrix(lattice(D, i)))
    Ge = automorphism_group_generators(L, ambient_representation = true, bacher_depth = 1)
    test_automorphisms(L, Ge, true)
    Ge = automorphism_group_generators(L, ambient_representation = false, bacher_depth = 1)
    test_automorphisms(L, Ge, false)
    @test automorphism_group_order(L) == lattice_automorphism_group_order(D, i)
  end

  # automorphisms for indefinite of rank 2
  U = hyperbolic_plane_lattice()
  G = @inferred automorphism_group_generators(U)
  @test length(G) == 2
  @test all(m -> multiplicative_order(m) == 2, G)
  @test_throws ArgumentError automorphism_group_order(U)

  g = integer_genera((1,1), 12)
  Lg = representative.(g)
  for L in Lg
    V = ambient_space(L)
    G = @inferred automorphism_group_generators(L, ambient_representation = false)
    @test all(m -> m*gram_matrix(L)*transpose(m) == gram_matrix(L), G)
    G = @inferred automorphism_group_generators(L)
    @test all(m -> m*gram_matrix(V)*transpose(m) == gram_matrix(V), G)
  end
  # isometry

  for (m, o) in lattices_and_aut_order
    n = length(m[1])
    G = matrix(ZZ, n, n, reduce(vcat, m))
    L = integer_lattice(gram = G)
    X = _random_invertible_matrix(n, -3:3)
    @assert abs(det(X)) == 1
    L2 = integer_lattice(gram = X * G * transpose(X))
    b, T = is_isometric_with_isometry(L, L2)
    @test b
    @test T * gram_matrix(L2) * transpose(T) == gram_matrix(L)
    L2 = integer_lattice(X, gram = G)
    b, T = is_isometric_with_isometry(L, L2)
    @test b
    @test T * gram_matrix(L2) * transpose(T) == gram_matrix(L)
  end

  D = lattice_database()
  l = number_of_lattices(D)
  for i in 1:min(l, 200)
    L = lattice(D, i)
    L = integer_lattice(gram = gram_matrix(L)) # to avoid caching
    n = rank(L)
    X = change_base_ring(QQ, _random_invertible_matrix(n, -3:3))
    @assert abs(det(X)) == 1
    L2 = integer_lattice(gram = X * gram_matrix(L) * transpose(X))
    b, T = is_isometric_with_isometry(L, L2)
    @test b
    @test T * gram_matrix(L2) * transpose(T) == gram_matrix(L)
  end

  # Call the Bacher polynomials
  for i in [ 1, 101, 113 ] # triggering different checks in the Bacher polynomials
    L = integer_lattice(gram = gram_matrix(lattice(D, i)))
    n = rank(L)
    X = change_base_ring(QQ, _random_invertible_matrix(n, -3:3))
    @assert abs(det(X)) == 1
    L2 = integer_lattice(gram = X * gram_matrix(L) * transpose(X))
    b, T = is_isometric_with_isometry(L, L2, bacher_depth = 1)
    @test b
    @test T * gram_matrix(L2) * transpose(T) == gram_matrix(L)
  end

  #discriminant of a lattice
  L = integer_lattice(ZZ[1 0; 0 1], gram = matrix(QQ, 2,2, [2, 1, 1, 2]))
  @test discriminant(L) == -3

  G = matrix(ZZ, 2, 2, [2, 1, 1, 2])
  L = integer_lattice(gram=G)
  @test norm(L)==2
  G = (1//4)*matrix(QQ, 2, 2, [2, 1, 1, 2])
  L = integer_lattice(gram=G)
  @test norm(L)==1//2
  G = matrix(ZZ, 0, 0, [])
  L = integer_lattice(gram=G)
  @test norm(L) == 0
  @test scale(L) == 0
  @test level(L) == 1


  #orthogonal submodule of a lattice
  V = quadratic_space(QQ, QQ[1 0 0; 0 1 0; 0 0 1])
  L = lattice(V, ZZ[1 -1 0; 0 1 -1])
  S = lattice(V, ZZ[1 -1 0;])
  submod = orthogonal_submodule(L, S)
  @test  basis_matrix(submod) == matrix(QQ, 1, 3, [1 1 -2])

  @test !is_indefinite(L)
  @test is_definite(L)
  @test is_positive_definite(L)
  @test !is_negative_definite(L)
  @test L+L == L
  @test intersect(L,L) == L
  @test 2*L == L*2
  @test 0*L == L*0
  @test (1//2)L*2 == L
  @test !(L == 2*L)

  gram = QQ[-2 1 0 0 0 0 0 0 0 0; 1 -2 1 1 0 0 0 0 0 0; 0 1 -2 1 0 0 0 0 0 0; 0 1 1 -2 0 0 0 0 0 0; 0 0 0 0 -2 1 0 0 0 0; 0 0 0 0 1 -2 1 0 0 0; 0 0 0 0 0 1 -2 1 0 1; 0 0 0 0 0 0 1 -2 1 0; 0 0 0 0 0 0 0 1 -2 0; 0 0 0 0 0 0 1 0 0 -2]
  BS = QQ[1 0 0 0 0 0 0 0 0 0; 0 1 0 0 0 0 0 0 0 0; 0 0 1 0 0 0 0 0 0 0; 0 0 0 1 0 0 0 0 0 0]
  BH = QQ[3 12 11 11 0 0 0 0 0 0]
  V = quadratic_space(QQ,gram)
  L = lattice(V, BS)
  H = lattice(V, BH)
  R = orthogonal_submodule(L,H)
  @test is_sublattice(L,R)

  # local modification
  L = rescale(Hecke.root_lattice(:A,3),15)
  M = Hecke.maximal_integral_lattice(L)
  M1 = Hecke._maximal_integral_lattice(L) # legacy
  @test genus(M) == genus(M1)
  for p in prime_divisors(ZZ(discriminant(L)))
    M = Hecke.local_modification(M, L, p)
  end
  @test genus(M) == genus(L)

  # maximal integral lattice
  G = ZZ[3 0 0 0 0 0 0 0 0 0 0 0;
         0 18 0 0 0 0 0 0 0 0 0 0;
         0 0 9 0 0 0 0 0 0 0 0 0;
         0 0 0 9 0 0 0 0 0 0 0 0;
         0 0 0 0 9 0 0 0 0 0 0 0;
         0 0 0 0 0 9 0 0 0 0 0 0;
         0 0 0 0 0 0 9 0 0 0 0 0;
         0 0 0 0 0 0 0 9 0 0 0 0;
         0 0 0 0 0 0 0 0 9 0 0 0;
         0 0 0 0 0 0 0 0 0 9 0 0;
         0 0 0 0 0 0 0 0 0 0 9 0;
         0 0 0 0 0 0 0 0 0 0 0 54]
  L = integer_lattice(gram = G)
  LL = @inferred Hecke.maximal_integral_lattice(L)
  @test isone(norm(LL))

  G = QQ[1 0 0 0; 0 2 0 0; 0 0 17 0; 0 0 0 6]
  V = quadratic_space(QQ, G)
  B = QQ[2 0 0 0; 1 1 0 0; 1 0 1 0; 1//2 1//4 1//2 1//4]
  L = lattice(V, B)
  Ld = dual(L)
  @test is_sublattice(Ld,L)
  discriminant_group(L)

  # Kernel lattice
  L = root_lattice(:A, 2)
  f = matrix(ZZ, 2, 2, [0, 1, 1, 0])
  L1 = lattice(ambient_space(L), ZZ[1 1])
  L2 = lattice(ambient_space(L), ZZ[1 -1])
  L3 = lattice(ambient_space(L), ZZ[1 0])
  M = kernel_lattice(L, f - 1)
  @test basis_matrix(M) == QQ[1 1;]
  M = kernel_lattice(L, f - 1, ambient_representation = false)
  @test basis_matrix(M) == QQ[1 1;]
  M1 = kernel_lattice(L1, f - 1)
  M2 = kernel_lattice(L2, f - 1)
  @test_throws ArgumentError M3 = kernel_lattice(L3, f - 1)
  @test rank(M1) == 1
  @test rank(M2) == 0
  g = matrix(ZZ,1,1,[1])
  M0 = kernel_lattice(L1,g, ambient_representation =false)
  @test rank(M0) == 0

  f = matrix(QQ, 2, 2, [0, 1, 1, 0])
  M = kernel_lattice(L, f - 1)
  @test basis_matrix(M) == QQ[1 1;]
  M = kernel_lattice(L, f - 1, ambient_representation = false)
  @test basis_matrix(M) == QQ[1 1;]

  L = integer_lattice(QQ[1 0; 0 2])
  f = matrix(QQ, 2, 2, [0, 1, 0, 0])
  @test_throws Union{ErrorException, InexactError} kernel_lattice(L, f)
  M = kernel_lattice(L, f, ambient_representation = false)
  @test basis_matrix(M) == QQ[0 2;]

  L = root_lattice(:A, 7)
  f = matrix(QQ, 7, 7, [ 1  1  1  1  1  1  1;
                         0 -1 -1 -1 -1 -1 -1;
                         0  1  0  0  0  0  0;
                         0  0  1  0  0  0  0;
                         0  0  0  1  0  0  0;
                         0  0  0  0  1  0  0;
                         0  0  0  0  0  1  0])
  M = @inferred coinvariant_lattice(L, f)
  @test rank(M) == 6
  ok, p = is_elementary_with_prime(M)
  @test ok
  @test p == multiplicative_order(f)

  @test_throws ErrorException root_lattice(:F, 3)
  @test_throws ArgumentError root_lattice(:D, 1)

  L = root_lattice(:A, 2)
  @test signature_tuple(L) == (2,0,0)
  @test local_basis_matrix(L, 2) == 1
  @test local_basis_matrix(L, ideal(ZZ,2)) == 1
  @test det(L) == 3
  G = automorphism_group_generators(L)
  N = invariant_lattice(L, G)
  @test ambient_space(N) === ambient_space(L)
  @test rank(N) == 0
  @test invariant_lattice(L, identity_matrix(QQ, 2)) == L

  L = [root_lattice(:D,i) for i in 2:10]
  @test all(l -> det(l) == 4, L)
  @test all(iseven, L)
  @test all(l -> norm(l) == 2, L)


  @test root_lattice(:D, 3) != root_lattice(:A, 2)
  # relies on caching
  @test root_lattice(:D, 3) == root_lattice(:A, 3)

  L = root_lattice(:D,4)
  @test norm(L) == 2
  @test automorphism_group_order(L) == 1152

  L = root_lattice(:E,6)
  @test discriminant(L) == -3
  @test iseven(L)
  @test norm(L) == 2
  @test Hecke.kissing_number(L) == 72

  L = root_lattice(:E,7)
  @test discriminant(L) == -2
  @test iseven(L)
  @test norm(L) == 2
  @test Hecke.kissing_number(L) == 126

  L = root_lattice(:E, 8)
  @test discriminant(L) == 1
  @test iseven(L)
  @test norm(L) == 2
  @test norm(L) == 2 # tests caching

  for n in 1:10
    L = hyperbolic_plane_lattice(n)
    @test iseven(L)
    @test det(L) == -n^2
    @test scale(L) == abs(n)
  end

  q = quadratic_space(QQ, QQ[2 1; 1 2])
  L = lattice(q, QQ[0 0; 0 0], is_basis = false)
  g = automorphism_group_generators(L)
  @test rank(L) == 0
  @test g == [identity_matrix(QQ, 2)]

  # membership check
  G = QQ[1 0 0 0; 0 2 0 0; 0 0 17 0; 0 0 0 6]
  V = quadratic_space(QQ, G)
  B = QQ[2 0 0 0; 1 1 0 0; 1 0 1 0; 1//2 1//4 1//2 1//4]
  L = lattice(V, B)
  x1 = [27//11, 1, 1//7, 2]
  x2 = [2//1, 14//2, 5//1, 9//3]
  x4 = [2, 1, 0, 1, 2]
  v = [1//2]
  l = integer_lattice(matrix(QQ,1,1,[1//2;]))
  @test !(x1 in L)
  @test_throws ArgumentError is_primitive(L, v)
  @test divisibility(L, x1) == 1//154
  @test !(x2 in L)
  @test divisibility(L, x2) == 1//2
  @test B[1,:] in L
  @test is_primitive(L, B[1,:])
  @test !is_primitive(L, 2*B[1,:])
  @test divisibility(L, B[1,:]) == 1
  @test_throws ArgumentError divisibility(L, B[1,2:end])
  @test [B[4,i] for i in 1:ncols(B)] in L
  @test divisibility(L, [B[4,i] for i in 1:ncols(B)]) == 1
  @test_throws ArgumentError divisibility(L, B[1:2, :])
  @test_throws ArgumentError x4 in L
  @test_throws ArgumentError divisibility(L, x4)
  @test v in l
  @test is_primitive(l, v)
  @test divisibility(l, v) == 1//4

  U2 = hyperbolic_plane_lattice(2)
  B = basis_matrix(U2)
  v = B[1,:]+B[2,:]
  @test is_primitive(U2, v)
  @test divisibility(U2, v) == 2

  # Mass of lattices
  E8 = root_lattice(:E, 8)
  @test mass(E8) == 1//automorphism_group_order(E8)

  F23a = integer_lattice(gram = matrix(ZZ,2,2,[2 1; 1 12]))
  F23b = integer_lattice(gram = matrix(ZZ,2,2,[4 1; 1 6]))

  @test mass(F23a) == mass(F23b) == 3//4

  # LLL-reduction

  L = representative(integer_genera((0,16), 768, max_scale = 6, even=true)[2])
  LL = lll(L) # L and LL are equal since they are in the same space
  @test L == LL

  LL = lll(L, same_ambient = false) # L and LL are not equal, but isometric
  @test_broken false && is_isometric_with_isometry(L, LL)[1] # tests takes too long

  L = representative(integer_genera((2,1), -1)[1])
  LL = lll(L)
  @test L == LL
  Lm = rescale(L, -1)
  @test Lm == lll(Lm)

  L = representative(integer_genera((3,11), 1)[2])
  LL = lll(L)
  @test L == LL

  L = representative(integer_genera((3,12), 3)[1])
  LL = lll(L)
  @test L == LL

  L = integer_lattice(gram=QQ[1//2;])
  @inferred lll(L)

  L = rescale(root_lattice(:A, 3), 1//2)
  @test genus(lll(L, same_ambient=false)) == genus(L)

  # Primitive extensions

  M = root_lattice(:E, 6)
  N = root_lattice(:E, 7)
  @test_throws ArgumentError primitive_closure(M, N) # Not in the same ambient space

  bM = basis_matrix(M)
  N1 = lattice_in_same_ambient_space(M, 2*bM[1:3,:])
  N2 = lattice_in_same_ambient_space(M, bM[4:6,:])
  N3 = @inferred primitive_closure(M, N1)

  @test_throws ArgumentError primitive_closure(N1, N2) # N2 not contained in \QQ N2
  @test_throws ArgumentError is_primitive(M, dual(M))  # M does not contain its dual
  @test !is_primitive(M, N1)  # Can't be primitive since its basis vector is not
  @test is_primitive(M, N2)
  @test is_primitive(M, N3)   # Primitive closure has to be primitive

  zM = lattice_in_same_ambient_space(M, bM[2:1,:]) # test for the zero lattice, always primitive
                                                   # since M is torsion-free
  @test is_primitive(M, zM)

  L = root_lattice(:E, 7)
  f = matrix(QQ, 7, 7, [1 2 3 2 1 1 1; -1 -2 -3 -3 -2 -1 -1; -1 -1 -1 0 0 0 -1; 1 0 0 0 0 0 0; 0 1 1 1 0 0 1; 0 0 0 0 1 1 0; 1 2 2 1 1 0 1])      # minpoly(f) = (x+1)*(x^6-x^5+x^4-x^3+x^2-x+1)
  g = matrix(QQ, 7, 7, [1 0 0 0 0 0 0; 0 1 0 0 0 0 0; 0 0 1 1 1 1 0; -1 -2 -3 -3 -2 -1 -1; 1 2 3 3 2 1 2; -1 -2 -3 -2 -1 -1 -2; 0 0 0 0 -1 -1 0]) # (x^2+x+1) divides minpoly(g)
  S = kernel_lattice(L, f+1)
  R = kernel_lattice(L, f^6-f^5+f^4-f^3+f^2-f+1)
  M = kernel_lattice(L, f)
  N = kernel_lattice(L, g^2 + g + 1)

  for lat in [S, R, M, N]
    @test is_primitive(L, lat)  # Kernel lattices are primitive
  end

  @test_throws ArgumentError glue_map(1//2*L, S, R) # 1//2*L is not all integral
  @test_throws ArgumentError glue_map(L, 2*S, R)    # 2*S is not primitive in L
  @test_throws ArgumentError glue_map(L, S, M)      # Sum of the ranks do not match
  @test_throws ArgumentError glue_map(L, R, N)      # R and N are not orthogonal

  glue, iS, iR = @inferred glue_map(L, S, R)
  @test is_bijective(glue)          # It is an anti-isometry so it has to be bijective
  HS = domain(glue)

  for a in collect(HS)
    @test a*a == -glue(a)*glue(a)   # Checking that it is indeed an anti-isometry
  end

  L2 = @inferred overlattice(glue)
  @test L2 == L  # We found back our initial overlattice
  L = integer_lattice(QQ[3 0]; gram=QQ[-2 1; 1 -2])
  D = discriminant_group(L)
  M = overlattice(L, sub(D,[6*i for i in gens(D)])[1])
  M1 = overlattice(L, [6*D[1]])
  @test M==M1
  @test is_sublattice(M, L)
  @test length(overlattices(L))==2
  @test length(overlattices(L;indices=[3]))==1


  L = integer_lattice(gram=ZZ[4;])
  @test length(overlattices(L;even=true))==1
  @test length(overlattices(L;even=false))==2

  # primary and elementary lattices

  L = integer_lattice(gram=matrix(ZZ, [[2, -1, 0, 0, 0, 0],[-1, 2, -1, -1, 0, 0],[0, -1, 2, 0, 0, 0],[0, -1, 0, 2, 0, 0],[0, 0, 0, 0, 6, 3],[0, 0, 0, 0, 3, 6]]))
  @test_throws ArgumentError is_primary_with_prime(dual(L))
  bool, p = @inferred is_primary_with_prime(L)
  @test !bool && p == -1

  for i in [6,7,8]
    L = root_lattice(:E, i)
    @test is_elementary(L, 9-i)
    @test i != 8 || is_unimodular(L)
  end

  for i in [1,2,4,6,10,12,16,18]
    A = root_lattice(:A, i)
    bool, p = @inferred is_elementary_with_prime(A)
    @test bool
    @test p == i+1
  end
  L = direct_sum(hyperbolic_plane_lattice(), root_lattice(:D, 7))[1]
  @test is_primary(L, 2) && !is_elementary(L, 2)
  @test is_unimodular(hyperbolic_plane_lattice())
end

@testset "isometry testing" begin
  u = ZZ[-69 -46 -58 17; -81 -54 -68 20; -54 -36 -45 13; -241 -161 -203 60]
  @test abs(det(u))==1
  L = integer_lattice(gram=ZZ[0 2 0 0; 2 0 0 0; 0 0 2 1; 0 0 1 2])
  M = integer_lattice(gram=u*gram_matrix(L)*transpose(u))
  @test Hecke.is_isometric(L, M)
  f, r = Hecke._is_isometric_indef_approx(L, M);
  G = genus(L)
  @test all(valuation(r,p)==0 for p in bad_primes(G))
  @test is_automorphous(G, r)

  # some trivia for code coverage
  L1 = hyperbolic_plane_lattice()
  L2 = hyperbolic_plane_lattice(2)
  @test !is_isometric(L1, L2)

  L1 = root_lattice(:A, 4)
  L2 = root_lattice(:D, 4)
  @test !is_isometric_with_isometry(L1, L2)[1]

  # Example from Conway Sloane Chapter 15 p.393
  L1 = integer_lattice(gram=ZZ[2 1 0; 1 2 0; 0 0 18])
  L2 = integer_lattice(gram=ZZ[6 3 0; 3 6 0; 0 0 2])
  @test genus(L1)==genus(L2)
  @test !Hecke.is_isometric(L1, L2)

  # A previously buggy example:
  G = matrix(QQ, 3, 3 ,[-2, 18, 7, 18, -2, 2, 7, 2, -2]);
  L1 = integer_lattice(gram = G);

  G = matrix(QQ, 3, 3 ,[-2, 7, 18, 7, -2, 2, 18, 2, -2]);
  L2 = integer_lattice(gram = G);
  @test is_isometric(L1,L2)

end

@testset "direct sums" begin
  L1 = root_lattice(:A, 6)
  L2 = root_lattice(:E, 7)
  L, inj, proj = @inferred biproduct([L1, L2])
  @test genus(L) == direct_sum(genus(L1), genus(L2))
  for i in 1:2, j in 1:2
    f = compose(inj[i], proj[j])
    m = f.matrix
    @test i != j ? iszero(m) : isone(m)
  end
end

@testset "Constructor checks" begin
  m = matrix(QQ, 2, 1, [1; -4])
  @test_throws ArgumentError integer_lattice(m)

  L = root_lattice(:E, 7)
  v = zero_matrix(QQ, 1, degree(L))
  @test v in L
  @test is_primitive(L, v)
  @test_throws ArgumentError lattice_in_same_ambient_space(L, v)
  @test rank(0*L) == 0
end

# Issue 1054

let
  B = matrix(QQ, 6, 6 ,[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])
  G = matrix(QQ, 6, 6 ,[876708188094148315826780735392810, 798141405233250328867679564294410, -352823337641433300965521329447720, 326768950610851461363580717982402, -690595881941554449465975342845028, 433433545243019702766746394677218, 798141405233250328867679564294410, 867615301468758683549323652197099, -301315621373858240463110267500961, 316796431934778296047626373086339, -725765288914917260527454069649226, 505082964151083450666500945258490, -352823337641433300965521329447720, -301315621373858240463110267500961, 809946152369211852531731702980788, -343784636213856787915462553587466, 84764902049682607076640678540130, -613908853150167850995565570653796, 326768950610851461363580717982402, 316796431934778296047626373086339, -343784636213856787915462553587466, 219957919673551825679009958633894, -226934633316066727073394927118195, 298257387132139131540277459301842, -690595881941554449465975342845028, -725765288914917260527454069649226, 84764902049682607076640678540130, -226934633316066727073394927118195, 671443408734467545153681225010914, -277626128761200144008657217470664, 433433545243019702766746394677218, 505082964151083450666500945258490, -613908853150167850995565570653796, 298257387132139131540277459301842, -277626128761200144008657217470664, 640432299215298238271419741190578])
  L = integer_lattice(B, gram = G)
  @test automorphism_group_order(L; use_everything=false) == 2
  @test is_isometric_with_isometry(L, L)[1]
  G = [ ZZ[15 0 2 0; 0 30 0 4; 2 0 32 0; 0 4 0 64],
        ZZ[0 15 0 2; 15 0 2 0; 0 2 0 32; 2 0 32 0]];
  C = Hecke.ZLatAutoCtx(G)
  @test Hecke.init(C) isa Hecke.ZLatAutoCtx
end

@testset "quadratic_lattice constructor" begin
  L = @inferred quadratic_lattice(QQ,QQ[1;])
  @test L isa ZZLat
  @test rank(L) == 1

  E8 = root_lattice(:E, 8)
  L = @inferred quadratic_lattice(QQ, gram = gram_matrix(E8))
  @test genus(L) == genus(E8)

  B = basis_matrix(dual(E8))
  L = @inferred quadratic_lattice(QQ, [B[i:i,:] for i in 1:nrows(B)], gram = gram_matrix(E8))
  @test genus(L) == genus(E8)
end

let
  L = integer_lattice(; gram = ZZ[3 0; 0 1])
  fl, v = @inferred is_modular(L, 3)
  @test !fl
  L = integer_lattice(; gram = ZZ[3 0; 0 3])
  fl, v = @inferred is_modular(L, 3)
  @test fl && v == 1
end

@testset "Hashes" begin
  L = root_lattice(:D, 5)
  @test length(unique!([L,lattice_in_same_ambient_space(L, basis_matrix(L))])) == 1
end

@testset "Hyperkaehler lattices" begin
  L = @inferred k3_lattice()
  @test is_unimodular(L)

  for S in [:K3, :Ab], extended in [true, false]
    L = @inferred mukai_lattice(S; extended)
    @test is_unimodular(L)
  end

  L = @inferred hyperkaehler_lattice(:K3; n = 3)
  @test det(L) == 4

  L = @inferred hyperkaehler_lattice(:Kum; n = 3)
  @test det(L) == 8

  L = @inferred hyperkaehler_lattice(:OG6)
  @test det(L) == -4

  L = @inferred hyperkaehler_lattice(:OG10)
  @test det(L) == -3
end

@testset "Fix irreducible components" begin
  B = matrix(QQ, 8, 16 ,[0, 0, 0, 0, 0, 0, 0, 0, 1, -1//2, 0, -1//2, 1//2, 1//2, 1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1//2, 0, -1//2, -1//2, -1//2, 1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1//2, 0, 1//2, -1//2, -1//2, 1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1//2, 0, -1//2, -1//2, 1//2, -1//2, 1//2, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1//2, 0, -1//2, -1//2, -1//2, 1//2, -1//2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1//2, -1, -1//2, -1//2, 1//2, -1//2, -1//2]);
  G = matrix(QQ, 16, 16 ,[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
  L = integer_lattice(B, gram = G);
  @test irreducible_components(L)[1] == L

  G = matrix(QQ, 10, 10, [-2 1 1 1 -1 -1 -1 1 -1 1; 1 -2 -1 -1 1 1 1 -1 1 0; 1 -1 -2 -1 0 0 0 0 1 0; 1 -1 -1 -2 0 1 0 -1 1 0; -1 1 0 0 -4 -2 -2 2 0 1; -1 1 0 1 -2 -4 0 2 -1 0; -1 1 0 0 -2 0 -4 2 0 1; 1 -1 0 -1 2 2 2 -4 1 0; -1 1 1 1 0 -1 0 1 -4 1; 1 0 0 0 1 0 1 0 1 -4]);
  B = matrix(QQ, 6, 10, [1 0 1 -1 1 -1 0 1 0 1; -1 1 -1 0 0 1 1 0 0 0; 1 0 1 0 0 -1 0 0 1 1; 0 0 0 0 -1 0 1 0 0 0; 0 0 0 0 -1 1 1 1 0 0; 0 0 1 -1 1 -1 0 1 1 0]);
  V = quadratic_space(QQ, G);
  L = lattice(V, B);
  @test rank.(irreducible_components(L)) == Int[6]
end

@testset "Sum of trivial lattices" begin
  L = integer_lattice(; gram=matrix(QQ, 0, 0, []))
  L2 = lattice(ambient_space(L))
  q = discriminant_group(L)
  q2 = discriminant_group(L2)
  @test rank(L + L2) == 0
  @test order(q + q2) == 1
end

@testset "Vectors of square and divisibility" begin
  # Nonregular symplectic involution on K3^[2]-type ihs manifolds
  B = matrix(QQ, 23, 23 ,[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
  G = matrix(QQ, 23, 23 ,[-4, -4, -4, -6, 6, -2, -2, 4, 0, -6, 2, -2, 3, -1, 0, 3, -5, 6, 1, -1, -10, -11, -1, -4, -18, -12, -6, 16, -2, -4, 6, 4, -8, 16, 2, 11, -3, 8, 15, 2, 21, 4, 1, -7, -8, -2, -4, -12, -10, -6, 12, -2, -4, 6, 2, -8, 8, 0, 7, -3, 4, 9, -3, 14, 3, 0, -11, -12, -2, -6, -6, -6, -14, 4, -4, -4, 4, -6, -14, -6, -8, -6, -11, -9, -6, -18, -2, -3, -5, -28, -30, -2, 6, 16, 12, 4, -26, 0, 2, -12, -12, 4, -26, -6, -27, -13, -21, -30, -14, -38, -12, -6, -5, -5, 1, -2, -2, -2, -4, 0, -4, -2, 0, -2, -6, -2, -4, -4, -6, -6, -4, -8, -2, -3, -3, -10, -12, -1, -2, -4, -4, -4, 2, -2, -4, 2, -2, -6, -2, -2, -2, -6, -4, -2, -8, 0, -1, -2, -12, -13, -2, 4, 6, 6, 4, -12, 0, 2, -8, -4, 4, -8, -2, -12, -6, -8, -12, -2, -16, -6, -2, 4, 4, 1, 0, 4, 2, -6, -12, -2, -2, -4, -12, -8, -20, -8, -20, -16, -18, -22, -20, -24, -9, -7, -23, -24, -1, -6, -8, -8, -14, 4, -6, -6, 4, -8, -20, -8, -10, -9, -16, -13, -10, -22, -4, -5, -7, -35, -38, -3, 2, 16, 8, -6, -26, -2, -2, -8, -20, -8, -42, -14, -37, -23, -32, -42, -34, -48, -15, -11, -34, -35, -1, -2, 2, 0, -8, -6, -4, -2, -2, -8, -10, -14, -10, -15, -13, -15, -16, -18, -15, -7, -6, -22, -24, -1, 3, 11, 7, -6, -27, -4, -2, -12, -20, -9, -37, -15, -36, -29, -34, -39, -33, -48, -18, -12, -32, -34, -1, -1, -3, -3, -11, -13, -6, -6, -6, -16, -16, -23, -13, -29, -26, -27, -29, -28, -29, -14, -11, -38, -41, -3, 0, 8, 4, -9, -21, -6, -4, -8, -18, -13, -32, -15, -34, -27, -28, -37, -34, -36, -16, -12, -36, -39, -2, 3, 15, 9, -6, -30, -4, -2, -12, -22, -10, -42, -16, -39, -29, -37, -44, -36, -53, -19, -13, -35, -37, -1, -5, 2, -3, -18, -14, -8, -8, -2, -20, -22, -34, -18, -33, -28, -34, -36, -42, -35, -15, -14, -55, -59, -4, 6, 21, 14, -2, -38, -2, 0, -16, -24, -4, -48, -15, -48, -29, -36, -53, -35, -60, -21, -13, -29, -30, 0, 1, 4, 3, -3, -12, -3, -1, -6, -9, -5, -15, -7, -18, -14, -16, -19, -15, -21, -10, -6, -15, -16, -1, -1, 1, 0, -5, -6, -3, -2, -2, -7, -7, -11, -6, -12, -11, -12, -13, -14, -13, -6, -6, -17, -18, -1, -10, -7, -11, -28, -5, -10, -12, 4, -23, -35, -34, -22, -32, -38, -36, -35, -55, -29, -15, -17, -78, -82, -7, -11, -8, -12, -30, -5, -12, -13, 4, -24, -38, -35, -24, -34, -41, -39, -37, -59, -30, -16, -18, -82, -88, -7, -1, -2, -2, -2, 1, -1, -2, 1, -1, -3, -1, -1, -1, -3, -2, -1, -4, 0, -1, -1, -7, -7, -2])
  L = integer_lattice(B, gram = G)
  f = matrix(QQ, degree(L), degree(L), [-1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0; 0 -1 0 0 -1 0 0 -1 0 0 -1 -1 1 0 0 0 0 0 0 0 0 0 0; 0 -1 -1 0 -1 0 -1 -1 -1 0 0 -1 0 1 0 0 0 0 0 0 0 0 0; 0 0 0 0 -1 -1 -1 0 -1 0 0 -1 0 0 1 0 0 0 0 0 0 0 0; 0 0 0 0 -1 0 0 -1 0 -1 -1 0 0 0 0 1 0 0 0 0 0 0 0; -1 0 -1 -1 -1 -1 -1 0 0 0 -1 0 0 0 0 0 1 0 0 0 0 0 0; 0 0 0 0 -1 0 0 -1 -1 0 -1 0 0 0 0 0 0 1 0 0 0 0 0; 0 0 0 0 0 -1 0 -1 -1 0 0 0 0 0 0 0 0 0 1 0 0 0 0; 0 0 0 0 0 -1 0 0 -1 0 0 0 0 0 0 0 0 0 0 1 0 0 0; -1 0 -1 -1 0 0 -1 0 -1 -1 -1 0 0 0 0 0 0 0 0 0 1 0 0; -1 0 -1 -1 0 -1 -1 0 -1 -1 -1 0 0 0 0 0 0 0 0 0 0 1 0; 0 0 0 0 0 0 -1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1])
  C = coinvariant_lattice(L, f) # This is the D_12^+(2) lattice
  l = vectors_of_square_and_divisibility(L, C, [(2, 1), (10, 2)])
  @test length(l) == 12
  @test all(a -> a[2:3] == (10, 2), l)

  E8 = rescale(root_lattice(:E, 8), 1//2)
  l = vectors_of_square_and_divisibility(E8, Dict(1//2 => [1]))
  @assert length(l) == 120 # Number of roots in E_8
end

@testset "Fix extended ADE lattices" begin
  for n in 1:6
    _, v = Hecke.extended_ade(:A, n)
    @test all(isone, v)
  end
  for n in 4:10
    _, v = Hecke.extended_ade(:D, n)
    @test all(isone, view(v, 1:1, 1:3))
    @test all(==(2), view(v, 1:1, 4:n))
    @test isone(v[1, n+1])
  end
end

@testset "Enumeration of even root lattices" begin
  rl = Vector{ZZLat}[root_lattices(i) for i in 1:9]
  @test length.(rl) == [1, 2, 3, 6, 9, 16, 24, 40, 58]

  rs6 = Set.(root_symbols(6))
  rl6 = Set.(first.(root_lattice_recognition.(root_lattices(6))))
  @test issetequal(rs6, rl6)
end

@testset "Neighbors" begin
  L = integer_lattice(gram = matrix(QQ, 3, 3, [2, 1, -1, 1, 2, -1, -1, -1, 8]))
  N = neighbours(L, 3)
  @test length(N) == 2
  @test !is_isometric(N[1], N[2])
  @test index(L, intersect(L, N[1])) == 3
  @test index(L, intersect(L, N[2])) == 3
end

@testset "Shortest vectors sublattice" begin
  L = integer_lattice(gram = matrix(QQ, 3, 3, [2,0,0,0,2,1,0,1,6]))
  @test shortest_vectors_sublattice(L) == lattice(ambient_space(L), ZZ[1 0 0; 0 1 0])
end


@testset "Root lattices" begin
  r = rescale(root_lattice(:A,4),2)
  R, types, components = root_lattice_recognition_fundamental(r)
  @test rank(R)==0
  @test isempty(types)
  @test isempty(components)

  g = ZZ[-2 1 0 1 1; 1 -2 1 0 0; 0 1 -2 0 0; 1 0 0 -2 0; 1 0 0 0 -2]
  @test Hecke.ADE_type(g) == (:D, 5)
  t, I = Hecke.find_permutaton_and_ADE_type(g)
  @test t == :D
  @test g[I,I] == -Hecke._root_lattice_D(5)

  H1 = matrix(QQ, 4, 4, [-2 0 1 0; 0 -2 0 1; 1 0 -2 1; 0 1 1 -2]) # type A4, Permutation (1, 4, 2, 3)

  # type A20, Permutation (8, 4, 9, 5, 20, 17, 14, 18, 13, 10, 2, 3, 12, 16, 1, 15, 7, 19, 6, 11)
  # inverse Permutation: [15, 11, 12, 2, 4, 19, 17, 1, 3, 10, 20, 13, 9, 7, 16, 14, 6, 8, 18, 5]
  H2 = matrix(QQ, 20, 20, [-2 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0; 0 -2 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0; 1 0 -2 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0; 0 1 0 -2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0; 0 0 0 0 -2 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0; 0 0 0 0 0 -2 0 1 0 0 0 0 0 1 0 0 0 0 0 0; 0 0 0 0 0 0 -2 0 1 0 0 0 0 0 0 1 0 0 0 0; 0 0 0 0 0 1 0 -2 0 0 0 0 0 0 0 0 0 1 0 0; 0 0 0 0 0 0 1 0 -2 0 0 0 1 0 0 0 0 0 0 0; 0 0 1 0 0 0 0 0 0 -2 0 0 0 0 0 0 0 0 0 1; 0 0 0 0 0 0 0 0 0 0 -2 1 0 0 1 0 0 0 0 0; 0 1 0 0 0 0 0 0 0 0 1 -2 0 0 0 0 0 0 0 0; 0 0 0 0 0 0 0 0 1 0 0 0 -2 0 0 0 0 0 0 1; 0 0 0 0 0 1 0 0 0 0 0 0 0 -2 0 1 0 0 0 0; 0 0 0 0 0 0 0 0 0 0 1 0 0 0 -2 0 0 0 0 0; 0 0 0 0 0 0 1 0 0 0 0 0 0 1 0 -2 0 0 0 0; 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 -2 0 1 0; 0 0 0 0 1 0 0 1 0 0 0 0 0 0 0 0 0 -2 0 0; 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 1 0 -2 0; 0 0 0 0 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 -2])

  # type D10, Permutation [7, 2, 1, 8, 9, 10, 3, 5, 4, 6]
  # inverse Permutation [3, 2, 7, 9, 8, 10, 1, 4, 5, 6]
  H4 = matrix(QQ, 10, 10, [-2 0 0 1 0 0 0 0 0 1; 0 -2 0 0 0 0 1 0 0 0; 0 0 -2 0 0 0 1 0 0 0; 1 0 0 -2 1 0 0 0 0 0; 0 0 0 1 -2 1 0 0 0 0; 0 0 0 0 1 -2 0 0 0 0; 0 1 1 0 0 0 -2 0 1 0; 0 0 0 0 0 0 0 -2 1 1; 0 0 0 0 0 0 1 1 -2 0; 1 0 0 0 0 0 0 1 0 -2])

  # type D10, Permutation [8, 10, 5, 9, 6, 4, 2, 3, 7, 1]
  # inverse Permutation [10, 7, 8, 6, 3, 5, 9, 1, 4, 2]
  H5 = matrix(QQ, 10, 10, [-2 0 0 1 0 0 0 0 1 0; 0 -2 0 1 0 0 0 0 0 0; 0 0 -2 0 1 1 0 0 0 0; 1 1 0 -2 0 0 0 0 0 0; 0 0 1 0 -2 0 0 0 1 0; 0 0 1 0 0 -2 0 1 0 0; 0 0 0 0 0 0 -2 1 0 0; 0 0 0 0 0 1 1 -2 0 1; 1 0 0 0 1 0 0 0 -2 0; 0 0 0 0 0 0 0 1 0 -2])

  # type D10, Permutation [10, 5, 1, 9, 3, 4, 7, 2, 6, 8]
  # inverse Permutation [3, 8, 5, 6, 2, 9, 7, 10, 4, 1]
  H6 = matrix(QQ, 10, 10, [-2 0 0 1 0 0 0 0 0 0; 0 -2 0 0 0 1 0 0 1 0; 0 0 -2 0 1 0 0 0 0 0; 1 0 0 -2 0 0 0 0 0 1; 0 0 1 0 -2 1 0 1 0 0; 0 1 0 0 1 -2 0 0 0 0; 0 0 0 0 0 0 -2 0 1 1; 0 0 0 0 1 0 0 -2 0 0; 0 1 0 0 0 0 1 0 -2 0; 0 0 0 1 0 0 1 0 0 -2])

  # type E6, Permutation [6, 5, 4, 2, 3, 1]
  # inverse Permutation [6, 4, 5, 3, 2, 1]
  H7 = matrix(QQ, 6, 6, [-2 0 0 0 1 0; 0 -2 1 0 0 0; 0 1 -2 0 1 0; 0 0 0 -2 1 1; 1 0 1 1 -2 0; 0 0 0 1 0 -2])

  # type E7, Permutation [5, 1, 6, 4, 7, 2, 3]
  # inverse Permutation [2, 6, 7, 4, 1, 3, 5]
  H8 = matrix(QQ, 7, 7, [-2 0 1 1 0 0 0; 0 -2 0 0 0 1 0; 1 0 -2 0 0 0 0; 1 0 0 -2 0 0 1; 0 0 0 0 -2 0 1; 0 1 0 0 0 -2 1; 0 0 0 1 1 1 -2])

  H = [H1,H2,H4,H5,H6,H7,H8]
  for g in H
    t, I = Hecke.find_permutaton_and_ADE_type(g)
    @test g[I,I] == -gram_matrix(root_lattice(t,nrows(g)))
  end
end

@testset "Automorphism compression regression" begin
  # These lattices failed in the fallback compression.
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
  Random.seed!(21)
  L = integer_lattice(; gram=G, cached=false)
  Hecke.__assert_has_automorphisms(L; redo=true, short_vectors_direct=false,
    use_dual=true, use_everything=true, search_invariant_subspace=true,
    do_lll=false, depth=0)
  @test automorphism_group_order(L) == 58060800
  @test all(g * G * transpose(g) == G
            for g in L.automorphism_group_generators)

  G = matrix(ZZ, [
       2  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0  0;
       0  6 -3  3  3  3  3  0  3 -3 -3  3 -3  3  3  3  3  3;
       0 -3  6  0  0  0  0  0 -3  3  3 -3  3 -3 -3 -3 -3 -3;
       0  3  0  6  3  3  3  0  3 -3 -3  3 -3  3  3  3  3  3;
       0  3  0  3  6  3  3  0  3 -3  0  0  0  0  0  0  0  3;
       0  3  0  3  3  6  3  0  3 -3 -3  3 -3  3  3  3  0  0;
       0  3  0  3  3  3  6  0  3 -3 -3  0 -3  0  3  3  0  3;
       0  0  0  0  0  0  0  6  3  3 -3 -3 -3 -3  3  0 -3 -3;
       0  3 -3  3  3  3  3  3 12  0 -6  0 -6  0  6  6  3  3;
       0 -3  3 -3 -3 -3 -3  3  0 12  0 -6  0 -6  0 -3 -3 -3;
       0 -3  3 -3  0 -3 -3 -3 -6  0 12  0  9  0 -9 -3  0  0;
       0  3 -3  3  0  3  0 -3  0 -6  0 12 -3  9  3  6  6  3;
       0 -3  3 -3  0 -3 -3 -3 -6  0  9 -3 12  0 -9 -6  0  0;
       0  3 -3  3  0  3  0 -3  0 -6  0  9  0 12  3  6  6  3;
       0  3 -3  3  0  3  3  3  6  0 -9  3 -9  3 12  6  0  0;
       0  3 -3  3  0  3  3  0  6 -3 -3  6 -6  6  6 12  6  3;
       0  3 -3  3  0  0  0 -3  3 -3  0  6  0  6  0  6 12  6;
       0  3 -3  3  3  0  3 -3  3 -3  0  3  0  3  0  3  6 12;
  ])
  Random.seed!(1)
  L = integer_lattice(; gram=G, cached=false)
  Hecke.__assert_has_automorphisms(L; redo=true, short_vectors_direct=false,
    use_dual=true, use_everything=true, search_invariant_subspace=true,
    do_lll=false, depth=0)
  @test automorphism_group_order(L) == 4838400
  @test all(g * G * transpose(g) == G
            for g in L.automorphism_group_generators)
end

@testset "Repeated root components" begin
  # Several copies of a root lattice: O(R^b) is the wreath product of O(R)
  # with the symmetric group on the b copies.
  for (R, n, b, order) in [(:D, 4, 3, ZZ(1152)^3 * 6),
                           (:A, 3, 4, ZZ(48)^4 * 24),
                           (:E, 7, 2, ZZ(2903040)^2 * 2),
                           (:A, 6, 2, ZZ(10080)^2 * 2),
                           (:A, 4, 3, ZZ(240)^3 * 6)]
    G = diagonal_matrix([gram_matrix(root_lattice(R, n)) for _ in 1:b])
    L = integer_lattice(; gram = G)
    @test automorphism_group_order(L) == order
    @test all(g * G * transpose(g) == G
              for g in automorphism_group_generators(L))
  end
end

@testset "Isometry corner cases" begin
  # Ranks 0 and 1, different ranks, and indefinite lattices.
  L0 = integer_lattice(; gram = zero_matrix(QQ, 0, 0))
  L1 = integer_lattice(; gram = QQ[2;])
  @test is_isometric_with_isometry(L0, L0) == (true, zero_matrix(QQ, 0, 0))
  @test is_isometric(L1, integer_lattice(; gram = QQ[2;]))
  @test !is_isometric(L1, integer_lattice(; gram = QQ[3;]))
  @test !is_isometric(L1, integer_lattice(; gram = QQ[-2;]))
  @test !is_isometric(root_lattice(:A, 2), root_lattice(:A, 3))
  @test is_isometric_with_isometry(L1, root_lattice(:A, 2)) ==
        (false, zero_matrix(QQ, 0, 0))
  U = integer_lattice(; gram = QQ[0 1; 1 0])
  @test_throws ErrorException is_isometric_with_isometry(U, U)
  @test_throws ArgumentError automorphism_group_order(U)
  I21 = integer_lattice(; gram = diagonal_matrix(QQ, [1, 1, -1]))
  @test_throws ArgumentError automorphism_group_generators(I21)
  @test !is_isometric(I21,
                      integer_lattice(; gram = diagonal_matrix(QQ, [1, 1, -3])))
  @test is_isometric(I21, integer_lattice(; gram = QQ[0 1 0; 1 0 0; 0 0 1]))
  @test !is_isometric(I21, U)
  @test !is_isometric(root_lattice(:A, 2), rescale(root_lattice(:A, 2), 2))

  # A genus with two spinor genera: L and its 3-neighbour N are not isometric.
  L = integer_lattice(; gram = diagonal_matrix(QQ, [1, 17, -289]))
  N = lattice(ambient_space(L), QQ[1//3 1//3 0; 0 3 0; 0 0 1])
  @test genus(L) == genus(N)
  @test !is_isometric(L, N)
  @test is_isometric(L, integer_lattice(; gram = gram_matrix(L),
                                        cached = false))
  @test is_isometric(N, integer_lattice(; gram = gram_matrix(N)))
end

@testset "Integer lattices with forms" begin
  # Preserve ordered forms through changes of basis, scaling and ambient restriction.
  J = QQ[0 1; -1 0]
  for (G, order) in ((QQ[2 -1; -1 2], 12), (identity_matrix(QQ, 2), 8))
    L = integer_lattice(; gram = G)
    @test automorphism_group_order(L) == order
    A = @inferred lattice_with_forms(L, [J])
    @test A isa LatticeWithForms
    @test automorphism_group_order(A) == div(order, 2)
    @test automorphism_group_order(A; algorithm = :plesken_souvignier) ==
          div(order, 2)
    gs = automorphism_group_generators(A; ambient_representation = false)
    @test all(g * G * transpose(g) == G && g * J * transpose(g) == J
              for g in gs)
    @test all(det(g) == 1 for g in gs)
    @test length(Hecke.closure(gs, *, identity_matrix(QQ, 2))) == div(order, 2)
    @test automorphism_group_order(L) == order
    @test automorphism_group_order(lattice_with_forms(L, [])) == order
    @test automorphism_group_order(lattice_with_forms(L, [zero_matrix(QQ, 2, 2)])) == order
    @test is_isometric(lattice_with_forms(L, []), lattice_with_forms(L, []))
    @test is_isometric_with_isometry(lattice_with_forms(L, []),
                                    lattice_with_forms(L, []))[1]
    @test !is_isometric(A, lattice_with_forms(L, [2 * J]))
    @test !is_isometric(A, lattice_with_forms(L, [-J + identity_matrix(QQ, 2)]);
                        algorithm = :plesken_souvignier)
    @test !is_isometric(A, lattice_with_forms(L, [-G]))
    @test !is_isometric(lattice_with_forms(L, [G, 2 * G]),
                       lattice_with_forms(L, [2 * G, G]))
    @test_throws ArgumentError is_isometric(A, lattice_with_forms(L, []))
    @test_throws ArgumentError lattice_with_forms(L, [identity_matrix(QQ, 3)])
    @test_throws ArgumentError lattice_with_forms(L, [1])
    N = rescale(L, -1)
    @test automorphism_group_order(lattice_with_forms(N, [J])) == div(order, 2)
    @test !is_isometric(A, lattice_with_forms(N, [J]))
  end

  for n in (4, 8)
    L = root_lattice(n == 4 ? :D : :E, n)
    G = gram_matrix(L)
    F = matrix(QQ, n, n, [mod(i + 2 * j, 5) for i in 1:n for j in 1:n])
    forms = [F - transpose(F), F, zero_matrix(QQ, n, n)]
    U = identity_matrix(QQ, n)
    for i in 1:(n - 1)
      U[i, i + 1] = i
    end
    M = integer_lattice(; gram = U * G * transpose(U))
    A = lattice_with_forms(L, forms)
    B = lattice_with_forms(M, [U * f * transpose(U) for f in forms])
    for (X, Y) in ((A, B), (B, A))
      fl, T = is_isometric_with_isometry(X, Y)
      @test fl
      @test abs(det(T)) == 1
      @test T * gram_matrix(Y.lattice) * transpose(T) == gram_matrix(X.lattice)
      @test all(T * h * transpose(T) == f for (f, h) in zip(X.forms, Y.forms))
    end
    @test automorphism_group_order(A) == automorphism_group_order(B)
  end

  L = integer_lattice(; gram = identity_matrix(QQ, 4))
  F = QQ[0 1 0 0; -1 0 0 0; 0 0 0 1; 0 0 -1 0]
  H = QQ[0 1 1 0; -1 0 0 0; -1 0 0 1; 0 0 -1 0]
  @test det(F) == det(H)
  @test !is_isometric(lattice_with_forms(L, [F]), lattice_with_forms(L, [H]))

  U = QQ[3 2; 1 1]
  for G in (QQ[1 1//2; 1//2 1], QQ[ZZ(2)^100 1; 1 ZZ(2)^100])
    L = integer_lattice(; gram = G)
    M = integer_lattice(; gram = U * G * transpose(U))
    A = lattice_with_forms(L, [J / 3])
    B = lattice_with_forms(M, [U * J * transpose(U) / 3])
    fl, T = is_isometric_with_isometry(A, B)
    @test fl
    @test T * gram_matrix(M) * transpose(T) == G
    @test T * B.forms[1] * transpose(T) == A.forms[1]
    @test automorphism_group_order(A) == automorphism_group_order(B)
    @test !is_isometric(A, lattice_with_forms(L, [J]))
  end

  G = QQ[2 -1 0; -1 2 0; 0 0 5]
  B = QQ[2 2 0; 0 2 0]
  L = integer_lattice(B; gram = G)
  F = QQ[0 1 3; -1 0 4; 5 6 7]
  A = lattice_with_forms(L, [F]; ambient = true)
  C = lattice_with_forms(L, [B * F * transpose(B)])
  @test A.forms == C.forms
  @test automorphism_group_order(A) == 6
  @test is_isometric(A, C)
  fl, T = is_isometric_with_isometry(A, C)
  @test fl && T * C.forms[1] * transpose(T) == A.forms[1]
  gs = automorphism_group_generators(A)
  @test all(g * G * transpose(g) == G for g in gs)
  @test all(B * g * F * transpose(g) * transpose(B) == A.forms[1] for g in gs)
  @test_throws ArgumentError lattice_with_forms(L, [J]; ambient = true)
  @test_throws ArgumentError lattice_with_forms(L, [F])
  F[1, 2] = 100
  @test A.forms == C.forms
  H = deepcopy(C.forms[1])
  D = lattice_with_forms(L, [H])
  H[1, 2] = 100
  @test D.forms == C.forms

  L = integer_lattice(; gram = QQ[2 1; 1 4])
  gs = automorphism_group_generators(L; ambient_representation = false)
  full_group = Hecke.closure(gs, *, identity_matrix(QQ, 2))
  F = QQ[1 2; 0 3]
  A = lattice_with_forms(L, [F])
  @test automorphism_group_order(A) ==
        count(g -> g * F * transpose(g) == F, full_group)

  Z = integer_lattice(zero_matrix(QQ, 0, 2))
  A = lattice_with_forms(Z, [identity_matrix(QQ, 2)]; ambient = true)
  @test automorphism_group_order(A) == 1
  @test automorphism_group_generators(A) == [identity_matrix(QQ, 2)]
  @test automorphism_group_generators(A; ambient_representation = false) ==
        [identity_matrix(QQ, 0)]
  @test is_isometric_with_isometry(A, A) == (true, zero_matrix(QQ, 0, 0))
  for (X, Y) in ((A, D), (D, A))
    @test is_isometric_with_isometry(X, Y) == (false, zero_matrix(QQ, 0, 0))
  end
  L = integer_lattice(; gram = QQ[2;])
  A = lattice_with_forms(L, [QQ[3;]])
  @test automorphism_group_order(A) == 2
  @test !is_isometric(A, lattice_with_forms(L, [QQ[4;]]))
  L = integer_lattice(; gram = QQ[1 0; 0 -1])
  A = lattice_with_forms(L, [J])
  @test_throws ArgumentError automorphism_group_order(A)
  @test_throws ArgumentError is_isometric(A, A)
end
