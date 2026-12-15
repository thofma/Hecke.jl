@testset "Spaces" begin
  Qx, x = polynomial_ring(QQ, "x")
  K, a = number_field(x^2 - 2, "a1")
  OK = maximal_order(K)
  p = 3*OK
  Kt, t = K["t"]

  infp = infinite_places(K)

  E, b = number_field(t^2 + 3)
  s = involution(E)

  F = GF(3)

  V = @inferred hermitian_space(E, E[1 1; 1 1;])
  @test 0 in diagonal(V)

  V = @inferred hermitian_space(E, 3)
  @test fixed_field(V) == base_field(E)
  @test sprint(show, V) isa String
  @test !is_quadratic(V)
  @test is_positive_definite(V)
  @test gram_matrix(V) == identity_matrix(E,3)
  @test V !== hermitian_space(E, 3, cached = false)
  v = matrix(E,1,3,[1,1,1])
  @test inner_product(V, v, v) == matrix(E,1,1,[3])

  @test_throws ArgumentError hermitian_space(E, E[1 b; b 1])
  @test_throws ArgumentError hermitian_space(E, QQ[1 0; 1 1])

  V = @inferred hermitian_space(E, QQ[1 2; 2 1])
  @test V === hermitian_space(E, QQ[1 2; 2 1])
  @test V !== hermitian_space(E, QQ[1 2; 2 1], cached = false)
  @test is_hermitian(V)
  @test !is_definite(V)
  @test involution(V) == s
  @test det(V) == -discriminant(V)

  U = hermitian_space(E, E[a 1; 1 1])
  V = hermitian_space(E, E[0 1; 1 0])
  W = hermitian_space(E, E[0 1 0; 1 0 0; 0 0 1])
  @test !Hecke.is_locally_hyperbolic(U,p)
  @test !Hecke.is_isotropic(U,p)
  @test Hecke.is_locally_hyperbolic(V,p)
  @test Hecke.is_isotropic(V,p)
  @test all(v -> Hecke.is_isotropic(V, v), infp)
  @test !Hecke.is_locally_hyperbolic(W,p)
  @test Hecke.is_isotropic(W,p)
  @test_throws AssertionError Hecke.is_locally_hyperbolic(V, 2*OK)

  @inferred rescale(V, -1)
  Vm = rescale(V, -1)
  @test gram_matrix(Vm) == -gram_matrix(V)


  Qx, x = polynomial_ring(QQ, "x")
  f = x^2-3
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2+(1)
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [(a), 0, 0, 0, (2 * a), 0, 0, 0, (a + 5)])
  V = hermitian_space(E, D)
  DD = matrix(E, 2, 2, [a + 3, 0, 0, (a + 2)])
  W = hermitian_space(E, DD)
  @test @inferred Hecke.is_represented_by(W, V)
  @test @inferred Hecke.is_represented_by(V, V)
  DD = E(a) * identity_matrix(E, 5)
  W = hermitian_space(E, DD)
  @test @inferred Hecke.is_represented_by(V, W)

  # they are not isometric at some dyadic prime ideal:
  DD = identity_matrix(E, 4)
  W = hermitian_space(E, DD)
  @test !(@inferred Hecke.is_represented_by(W, V))


  K, a = rationals_as_number_field()
  OK = maximal_order(K)
  Kt, t = K["t"]

  E, b = number_field(t^2+17)

  p = 2*OK
  q = 17*OK

  V = hermitian_space(E, E[102 b; -b 0])
  H = hermitian_space(E, E[0 1; 1 0])
  W = hermitian_space(E, E[1 1 2; 1 2 3; 2 3 1])

  @test_throws ErrorException hasse_invariant(V, p)
  @test_throws ErrorException witt_invariant(W, q)

  for r in [p,q]
    @test Hecke.is_locally_represented_by(V,H,r)
  end
  @test Hecke.is_represented_by(V,H)
  @test !Hecke.is_locally_represented_by(W,V,p)
  @test Hecke.is_locally_represented_by(V, W, p)
  @test !Hecke.is_represented_by(W,V)

  @test !is_isometric(V, W, ZZ(2))
  @test all(p -> is_isometric(V, H, ZZ(p)), PrimesSet(1, 20))


  Qx, x = QQ["x"]
  K, a = number_field(x^3+3, "a")
  Kt, t = K["t"]
  E, b = number_field(t^2-2, "b")

  U = hermitian_space(E, E[1 1;1 1])
  V1 = hermitian_space(E, E[102 b; -b 0])
  V2 = hermitian_space(E, E[1 0;0 1])
  H = hermitian_space(E, E[0 1; 1 0])
  W = hermitian_space(E, E[1 1 2; 1 2 3; 2 3 1])

  infp = infinite_places(K)

  @test_throws ArgumentError is_isometric(U, V)  # U is not regular
  @test is_isometric(V1, V1, infp[1])
  @test !is_isometric(V1, W, infp[2]) # infp[2] is complex but V and W don't have same rank
  @test is_isometric(V1, H)
  @test is_isometric(V1, V2)

  # Issue #2610
  Qx, x = QQ["x"]
  K, s5 = number_field(x^2 - 5, "s5")
  Ky, y = K["y"]
  E, a = number_field(y^2 - 2, "a")
  V1 = hermitian_space(E, E[1;;])
  V2 = hermitian_space(E, E[-1;;])
  u = 1 + a
  T = E[u;;]
  @test T * gram_matrix(V2) * transpose(map_entries(involution(V2), T)) == gram_matrix(V1)
  # the real places of K split in E and then
  # E_v = K_v x K_{v^\sigma} = RR^2
  @test is_isometric(V1, V2)
end

@testset "Dimensions at infinite places" begin
  # Local isometry preserves dimension, including for degenerate spaces.
  Qx, x = QQ["x"]
  K, a = number_field(x^3 + 3, "a")
  Kt, t = K["t"]
  for d in (-2, 2)
    E, b = number_field(t^2 - d, "b")
    V = hermitian_space(E, E[-1;;])
    W = hermitian_space(E, E[1 0; 0 0])
    U = hermitian_space(E, E[-1 0; 0 0])
    Z = hermitian_space(E, zero_matrix(E, 0, 0))
    Z1 = hermitian_space(E, E[0;;])
    for p in infinite_places(K)
      @test !is_isometric(V, W, p)
      @test !is_isometric(W, V, p)
      @test !is_isometric(Z, Z1, p)
      @test is_isometric(U, W, p) == (d > 0 || is_complex(p))
    end
  end
end

@testset "Isometry at the rational infinite place" begin
  # Test split and nonsplit quadratic extensions of QQ, locally and globally.
  p = only(real_places(QQ))
  for d in (-2, 2)
    E, b = quadratic_field(d)
    V = hermitian_space(E, E[1;;])
    W = hermitian_space(E, E[-1;;])
    U = hermitian_space(E, E[4;;])
    D = hermitian_space(E, E[1 0; 0 0])
    @test is_isometric(V, W, p) == (d > 0)
    @test is_isometric(V, W) == (d > 0)
    @test is_isometric(V, U, p)
    @test is_isometric(V, U)
    @test !is_isometric(V, D, p)
  end
end

@testset "diagonal with transform" begin
  E, b = cyclotomic_field_as_cm_extension(3)
  K = base_field(E)
  s = involution(E)
  Vh = hermitian_space(E, E[1 b 1; s(b) 4 s(b); 1 b 1])
  diag, U = @inferred diagonal_with_transform(Vh)
  @test diagonal(map_entries(K, U*gram_matrix(Vh)*map_entries(s, transpose(U)))) == diag
end

@testset "misc" begin
  Qx, x = polynomial_ring(QQ, "x")
  mipo = x^4 + 18*x^3 + 459*x^2 + 5202*x + 83521
  E1, a1 = number_field(mipo)
  E,iE1 = simplify(E1)
  a = inv(iE1)(a1)
  K, KtoE = subfield(E, [a+17^2*a^-1])
  EK, phiEK = relative_simple_extension(KtoE)
  OK = maximal_order(K)
  p = prime_ideals_over(OK, 5)[1]
  n = Hecke._non_norm_rep(EK, K, p)
  @test !is_local_norm(EK,n, p)
  @test iszero(valuation(n, p))

  Rx,x = polynomial_ring(QQ,:x)
  f = x^3 + 52*x^2 + 629*x + 289
  K, _a = number_field(f)
  b = -4//17*_a^2 - 72//17*_a - 3
  P = AbsSimpleNumFieldOrderIdeal[]
  I = real_places(K)[2:3]
  a = Hecke._find_quaternion_algebra(b,P,I)
  @test all(hilbert_symbol(a,b, p) == -1 for p in P)
  #@test all(v(a)< 0 && v(b)<0  for v in embedding.(I)) # .. doesnt work because domain complex
end

@testset "Hermitian spaces: printing, conversion and small ranks" begin
  # Printing, failing conversion of Gram matrices, caching, ranks 0 and 1
  K, a = rationals_as_number_field()
  Kt, t = K["t"]
  E, b = number_field(t^2 + 1, "b")
  OK = maximal_order(K)
  p3 = prime_decomposition(OK, 3)[1][1]
  p5 = prime_decomposition(OK, 5)[1][1]

  @test_throws ErrorException hermitian_space(E, identity_matrix(GF(2), 2))
  F, = quadratic_field(2)
  @test_throws ErrorException hermitian_space(E, identity_matrix(F, 2))

  V = hermitian_space(E, E[1 b; -b 3])
  @test gram_matrix(hermitian_space(E, ZZ[1 0; 0 3])) == E[1 0; 0 3]
  s = sprint(show, MIME"text/plain"(), V)
  @test startswith(s, "Hermitian space of dimension 2\n")
  @test occursin("with gram matrix\n[ 1   b]\n[-b   3]", s)
  @test sprint(show, V) == "Hermitian space of dimension 2"
  @test sprint(show, V; context = :supercompact => true) == "Hermitian space"

  Eabs, EabsToE = absolute_simple_field(V)
  @test absolute_simple_field(V) === (Eabs, EabsToE)
  @test degree(Eabs) == 2 && codomain(EabsToE) === E

  # Equal Gram matrices are isometric everywhere, different ranks are not.
  W = hermitian_space(E, E[1 b; -b 3]; cached = false)
  @test W !== V
  @test is_isometric(V, W, p5)
  @test !is_isometric(V, hermitian_space(E, 3))
  # det(V) = 2 = N(1 + b) is a norm
  @test is_isometric(V, hermitian_space(E, 2))

  # No isotropic vectors in rank 0 and 1; in rank 2 the space is isotropic
  # at p if and only if -det is a local norm: -1 is not a norm at 2.
  p2 = prime_decomposition(OK, 2)[1][1]
  @test !is_isotropic(hermitian_space(E, 0), p3)
  @test !is_isotropic(hermitian_space(E, 1), p3)
  @test is_isotropic(hermitian_space(E, 2), p5)
  @test is_isotropic(hermitian_space(E, 2), p3)
  @test !is_isotropic(hermitian_space(E, 2), p2)
  @test is_isotropic(hermitian_space(E, 3), p2)
  # a prime of E stands for the prime of K below it
  P2 = prime_decomposition(maximal_order(E), 2)[1][1]
  P5 = prime_decomposition(maximal_order(E), 5)[1][1]
  @test !is_isotropic(hermitian_space(E, 2), P2)
  @test is_isotropic(hermitian_space(E, 2), P5)
end

@testset "Inner product of hermitian spaces with integer entries" begin
  # Entries are coerced into E; linear in the first and semilinear in the
  # second argument, as for the Gram matrix
  K, a = rationals_as_number_field()
  Kt, t = K["t"]
  E, b = number_field(t^2 + 1, "b")
  V = hermitian_space(E, E[1 b; -b 3])
  @test inner_product(V, [1, 0], [0, 1]) == b
  @test inner_product(V, [0, 1], [1, 0]) == -b
  @test inner_product(V, [1, 2], [3, 4]) == 27 - 2*b
  @test inner_product(V, E.([1, 2]), E.([3, 4])) == 27 - 2*b
  @test inner_product(V, [QQ(1), ZZ(2)], [K(3), 4]) == 27 - 2*b
  # <b*e1, e2> = b * b and <e2, b*e1> = -b * conj(b)
  @test inner_product(V, [b, 0], [0, 1]) == -1
  @test inner_product(V, [0, 1], [b, 0]) == -1
  v = [b, 1]
  w = [1, b]
  vm = matrix(E, 1, 2, v)
  wm = matrix(E, 1, 2, w)
  @test inner_product(V, v, w) == inner_product(V, vm, wm)[1, 1]
  @test inner_product(V, w, v) == involution(V)(inner_product(V, v, w))
end
