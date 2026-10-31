@testset "PID homomorphisms and module interface" begin
  F, t = rational_function_field(GF(7), "t")
  Rinf = localization(F, degree)
  for (R, K, s) in ((ZZ, QQ, ZZ(2)),
                    (parent(numerator(t)), F, numerator(t)),
                    (Rinf, F, Rinf(inv(t))))
    A = matrix_algebra(K, 2)
    C = group_algebra(K, small_group(2, 1))
    B, D = basis(A), basis(C)
    L = Hecke.lattice(A, R, Hecke.coordinates(A, [K(1//2)*B[1], 3*B[2]]);
                      is_basis_matrix = true)
    N = Hecke.lattice(C, R, [D[1]])
    b = L.(basis(L))
    d = N(D[1])
    f = @inferred hom(L, N, [2*s*d, 3*s*d])
    x = 3*b[1] - b[2]

    @test f isa Hecke.AssociativeAlgebraLatticeMap
    @test !applicable(matrix, f)
    @test (@inferred domain(f)) === L
    @test (@inferred codomain(f)) === N
    mf = @inferred Hecke.underlying_map(f)
    @test domain(mf) === Hecke.underlying_module(L)
    @test codomain(mf) === Hecke.underlying_module(N)
    @test (@inferred image(f, x)) == 3*s*d
    @test (@inferred f(x)) == 3*s*d
    @test parent(f(x)) === N
    @test f(x + b[1]) == f(x) + f(b[1])
    @test f(s*x) == s*f(x)
    @test f(preimage(f, s*d)) == s*d
    @test parent(@inferred preimage(f, s*d)) === L
    @test f(f \ (s*d)) == s*d
    @test_throws ArgumentError preimage(f, d)
    @test_throws ArgumentError f(d)
    @test_throws ArgumentError preimage(f, b[1])

    I = @inferred image(f)
    Z = @inferred kernel(f)
    @test I == Hecke.lattice(C, R, [K(s)*D[1]])
    @test Z == Hecke.lattice(A, R, [Hecke.elem_in_algebra(-3*b[1] + 2*b[2])])
    @test algebra(I) === C && base_ring(I) === R
    @test algebra(Z) === A && base_ring(Z) === R
    @test issubset(I, N) && issubset(Z, L)
    @test rank(I) == rank(Z) == 1
    @test all(iszero(f(L(z))) for z in basis(Z))
    @test !(@inferred is_injective(f))
    @test !(@inferred is_surjective(f))
    @test !(@inferred is_bijective(f))

    onto = hom(L, N, Any[2*d, 3*D[1]])
    @test onto(x) == 3*d
    @test is_surjective(onto) && !is_injective(onto)
    iso = hom(L, L, [b[1] + s*b[2], b[2]])
    @test is_injective(iso) && is_surjective(iso) && is_bijective(iso)
    @test (@inferred preimage(iso, iso(x))) == x
    @test image(iso) == L && iszero(kernel(iso))
    wrapped = @inferred Hecke.AssociativeAlgebraLatticeMap(L, N, mf)
    @test wrapped(x) == f(x)
    @test Hecke.underlying_map(wrapped) === mf
    coordinates(f(x); copy = false)[1] = R(99)
    @test f(x) == 3*s*d
    @test x == 3*b[1] - b[2]

    text = sprint(show, MIME"text/plain"(), f)
    @test occursin("Homomorphism of associative algebra lattices", text)
    @test occursin("defined by", text) && occursin(" -> ", text)
    @test startswith(sprint(show, f), "Map: ")
    @test (@inferred show(IOBuffer(), MIME"text/plain"(), f)) === nothing
    @test (@inferred show(IOBuffer(), f)) === nothing

    Lequal = Hecke.lattice(A, R, basis(L))
    Nequal = Hecke.lattice(C, R, basis(N))
    @test Lequal == L && Lequal !== L
    @test Nequal == N && Nequal !== N
    @test_throws ArgumentError f(Lequal(Hecke.elem_in_algebra(x)))
    @test_throws ArgumentError preimage(f, Nequal(2*D[1]))
    @test_throws ArgumentError hom(L, N, [Nequal(D[1]), d])
    @test_throws ArgumentError hom(L, N, [D[2], D[1]])
    @test_throws ArgumentError hom(L, N, [d])
    @test_throws ArgumentError hom(L, N, [B[1], B[2]])
    @test_throws ArgumentError Hecke.AssociativeAlgebraLatticeMap(Lequal, N, mf)
    @test_throws ArgumentError Hecke.AssociativeAlgebraLatticeMap(L, Nequal, mf)
    Aother = matrix_algebra(K, 2)
    @test_throws ArgumentError hom(L, L, [basis(Aother)[1], basis(Aother)[2]])
  end
end

# Order homomorphisms commute with the action, including across ambient types.
@testset "Order-linear lattice maps" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  for (R, K) in ((ZZ, QQ), (R, K))
    A = matrix_algebra(K, 2)
    O = Hecke.AssociativeAlgebraOrders.order(lattice(A, R, basis(A)))
    L = lattice(A, O, basis(A))
    V = Hecke.regular_module(A)
    N = lattice(V, O, identity_matrix(K, 4))
    if R === ZZ
      f = hom(L, N, identity_matrix(K, 4))
    else
      @test_throws ArgumentError hom(L, N, identity_matrix(K, 4))
      F = Hecke.EmbeddedModules._hom(Hecke.underlying_module(L),
                                     Hecke.underlying_module(N),
                                     identity_matrix(K, 4))
      f = Hecke.AssociativeAlgebraLatticeMap(L, N, F)
    end
    @test is_bijective(f)
    @test image(f) == N
    @test iszero(kernel(f))
    x = L(one(A))
    o = O(A(K[0 1; 0 0]))
    @test f(x*o) == f(x)*o
    @test preimage(f, f(x)) == x
    D = diagonal_matrix(K.([1, 2, 3, 4]))
    @test_throws ArgumentError hom(L, L, D)
    C = Hecke.coefficient_lattice(L)
    if R === ZZ
      g = hom(C, C, D)
      @test is_injective(g)
      h = hom(L, L, zero_matrix(K, 4, 4))
    else
      @test_throws ArgumentError hom(C, C, D)
      M = Hecke.underlying_module(L)
      F = Hecke.EmbeddedModules._hom(M, M, D)
      @test_throws ArgumentError Hecke.AssociativeAlgebraLatticeMap(L, L, F)
      F = Hecke.EmbeddedModules._hom(M, M, zero_matrix(K, 4, 4))
      h = Hecke.AssociativeAlgebraLatticeMap(L, L, F)
    end
    @test kernel(h) == L
    @test iszero(image(h))
    if R === ZZ
      @test hom(L, N, N.(basis(N)))(x) == f(x)
    end
    @test_throws ArgumentError Hecke.multiplication_map(L, Hecke.elem_in_algebra(o); side = :right)
    m = Hecke.multiplication_map(L, Hecke.elem_in_algebra(o); side = :left)
    @test m(x*o) == m(x)*o
  end
end

# Both actions must commute with maps of two-sided lattices, also in small rank.
@testset "Commuting multiplication maps" begin
  A = matrix_algebra(QQ, 2)
  O = Hecke.AssociativeAlgebraOrders.order(lattice(A, ZZ, basis(A)))
  e = A(QQ[1 0; 0 0])
  a = A(QQ[0 1; 0 0])
  for side in (:left, :right, :twosided)
    L = lattice(A, O, basis(A); side)
    f = hom(L, L, 2*identity_matrix(ZZ, 4))
    @test f(L(one(A))) == 2*L(one(A))
    @test Hecke.id_hom(L)(L(one(A))) == L(one(A))
    Z = Hecke.zero_lattice(A, O; side)
    @test is_bijective(hom(Z, Z, zero_matrix(ZZ, 0, 0)))
    if side === :twosided
      @test_throws ArgumentError Hecke.multiplication_map(L, a; side = :left)
      @test_throws ArgumentError Hecke.multiplication_map(L, a; side = :right)
    else
      P = lattice(A, O, [e]; side, generate = true)
      @test is_bijective(hom(P, P, identity_matrix(ZZ, 2)))
      opposite = side === :left ? :right : :left
      @test_throws ArgumentError Hecke.multiplication_map(L, a; side)
      @test is_surjective(Hecke.multiplication_map(L, one(A); side = opposite))
    end
  end
end
