# Ring maps descend from assignments on coefficient-module generators.
@testset "Maps from associative algebra orders" begin
  function test_order_maps(R, K, I = nothing)
    A = matrix_algebra(K, 2)
    b = basis(A)
    L, generators = if I === nothing
      lattice(A, R, b), b
    else
      U = fractional_ideal(ideal(R, one(R)))
      J = inv(I)
      gs = [b[1]; [K(c)*b[2] for c in basis(I)];
            [K(c)*b[3] for c in basis(J)]; b[4]]
      lattice(A, R, pseudo_matrix(R, identity_matrix(K, 4), [U, I, J, U])), gs
    end
    O, P = AlgebraOrders.order(L), AlgebraOrders.order(L)
    gs = O.(generators)
    D = A(K[-1 0; 0 1])
    pairs = [x => P(D*Hecke.elem_in_algebra(x)*D) for x in gs]
    push!(pairs, (gs[1] + gs[end]) => (last(pairs[1]) + last(pairs[end])))
    f = @inferred hom(O, P, pairs)
    @test f isa AlgebraOrders.AssociativeAlgebraOrderMap
    @test domain(f) === O && codomain(f) === P
    @test f(one(O)) == one(P)
    @test is_bijective(f) && is_surjective(f) && is_injective(f)
    @test iszero(kernel(f)) && base_ring(kernel(f)) === O
    @test image(f) == AlgebraOrders.underlying_lattice(P)
    @test preimage(f, twosided_ideal(P, one(P))) == twosided_ideal(O, one(O))
    @test iszero(preimage(f, twosided_ideal(P, zero(P))))
    x = generators[1] + generators[2]
    Lx = lattice(A, R, [x])
    Ly = lattice(A, R, [D*x*D])
    @test image(f, Lx) == Ly
    @test preimage(f, Ly) == Lx
    J = left_ideal(O, O(b[1]))
    Jimg = image(f, J)
    @test Jimg == left_ideal(P, P(D*b[1]*D))
    @test is_left_ideal(Jimg) && !is_right_ideal(Jimg)
    for x in gs
      @test (@inferred f(x)) == P(D*Hecke.elem_in_algebra(x)*D)
      @test f(preimage(f, f(x))) == f(x)
      @test f(f \ f(x)) == f(x)
      for y in gs
        @test f(x*y) == f(x)*f(y)
        @test f(x+y) == f(x)+f(y)
      end
    end
    @test Hecke.id_hom(O)(one(O)) == one(O)
    i = Hecke.inclusion_map(O, P)
    @test i(one(O)) == one(P)
    @test preimage(i, one(P)) == one(O)
    @test is_bijective(i)
    @test_throws ArgumentError f(one(P))
    @test_throws ArgumentError preimage(f, one(O))
    @test_throws ArgumentError image(f, twosided_ideal(P, one(P)))
    @test_throws ArgumentError hom(O, P, [x => x for x in gs])
    @test_throws ArgumentError hom(O, P,
      [x => Hecke.elem_in_algebra(x) for x in gs])
    @test_throws ArgumentError hom(O, P,
      [Hecke.elem_in_algebra(x) => P(Hecke.elem_in_algebra(x)) for x in gs])
    @test_throws ArgumentError hom(O, P, [zero(O) => zero(P)])
    @test_throws ArgumentError hom(O, P, [x => zero(P) for x in gs])
    z = hom(O, P, [x => zero(P) for x in gs]; check = false)
    @test iszero(z(one(O)))
    bad = copy(pairs)
    push!(bad, gs[1] => last(pairs[1]) + one(P))
    @test_throws ArgumentError hom(O, P, bad; check = false)
    diagonal = [x => P(A(diagonal_matrix(K,
      [matrix(Hecke.elem_in_algebra(x))[1, 1],
       matrix(Hecke.elem_in_algebra(x))[2, 2]]))) for x in gs]
    @test_throws ArgumentError hom(O, P, diagonal)
    g = hom(O, A, [x => Hecke.elem_in_algebra(x) for x in gs])
    @test codomain(g) === A
    @test g(one(O)) == one(A)
    @test g(R(2)*one(O)) == Hecke.ring_map(g)(R(2))*g(one(O))
    for x in gs
      @test g(x) == Hecke.elem_in_algebra(x)
    end
    Z = AlgebraOrders.order(Hecke.zero_lattice(zero_algebra(K), R))
    zz = hom(Z, Z, Pair[])
    @test is_bijective(zz) && iszero(kernel(zz))
    @test zz(zero(Z)) == zero(Z)
    @test_throws ArgumentError hom(Z, P, Pair[])
  end
  for (R, K, _) in algebra_order_test_rings()
    test_order_maps(R, K)
  end
  for (R, K, I, _) in algebra_order_dedekind_test_rings()
    test_order_maps(R, K, I)
  end

  A = matrix_algebra(QQ, 1)
  B = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  P = AlgebraOrders.order(B, ZZ, basis(B))
  f = hom(O, P, [one(O) => one(P)])
  @test is_injective(f) && !is_surjective(f)
  @test rank(image(f)) == 1
  @test_throws ArgumentError preimage(f, P(B(QQ[1 0; 0 0])))
  @test f(one(O)) == one(P)
  @test preimage(f, one(P)) == one(O)
  I = twosided_ideal(O, one(O))
  @test_throws ArgumentError image(f, I)
  @test image(f, Hecke.coefficient_lattice(I)) == image(f)
  @test image(f, zero(I)) == twosided_ideal(P, zero(P))
  L = lattice(B, ZZ, [QQ(1//2)*one(B)])
  @test preimage(f, L) == lattice(A, ZZ, [one(A)])
  @test_throws ArgumentError image(f, lattice(A, ZZ, [QQ(1//2)*one(A)]))
  @test_throws ArgumentError image(f, L)
  @test_throws ArgumentError preimage(f, lattice(A, ZZ, [one(A)]))
  Qx, x = polynomial_ring(QQ, :x)
  A = associative_algebra(x^2 - x)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  e = O(basis(A)[2])
  T = AlgebraOrders.order(matrix_algebra(QQ, 1), ZZ, QQ[1;;])
  h = hom(O, T, [one(O) => one(T), e => zero(T)])
  @test is_surjective(h) && !is_injective(h)
  @test e in kernel(h) && !(one(O) in kernel(h))
  @test h(preimage(h, one(T))) == one(T)
  @test preimage(h, Hecke.zero_lattice(algebra(T), ZZ)) ==
        Hecke.coefficient_lattice(kernel(h))
  g = hom(O, ZZ, [one(O) => ZZ(1), e => ZZ(0)])
  @test codomain(g) === ZZ
  @test g(2*one(O) + 3*e) == 2
end

# The central image has rank one and extends to the full matrix ideal.
@testset "Algebra morphisms on order ideals" begin
  A = matrix_algebra(QQ, 2)
  O = AlgebraOrders.order(A, ZZ, basis(A))
  Z, j = center(O)
  _, iota = center(A)
  D = twosided_ideal(Z, 3)
  L = iota(D)
  @test L == lattice(A, ZZ, [3*one(A)])
  @test image(j, Hecke.coefficient_lattice(D)) == L
  @test L * O == lattice(A, ZZ, 3 .* basis(A))
  @test iszero(iota(zero(D)) * O)
  @test_throws ArgumentError iota(twosided_ideal(O, 3))
end
