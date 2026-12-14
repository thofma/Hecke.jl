# Lattice quotients and remainders delegate to embedded module operations.
@testset "Associative algebra lattice quotients" begin
  @testset "Normal-form remainders" begin
    F, t = rational_function_field(GF(7), "t")
    K, a = quadratic_field(-5)
    R = maximal_order(K)
    I = fractional_ideal(R, ideal(R, 2, R(1 + a)))
    for (R, K, p) in ((ZZ, QQ, QQ(3)),
                      (parent(numerator(t)), F, t),
                      (localization(F, degree), F, inv(t)), (R, K, K(2)))
      A = matrix_algebra(K, 2)
      B = basis(A)
      L = Hecke.lattice(A, R, [inv(p)*B[1], p*B[2]])
      x = L(K(-1)*inv(p)*B[1] + (p + 1)*p*B[2])
      Z = Hecke.zero_lattice(A, R)
      for N in (Hecke.lattice(A, R, [B[1]]), p*L, Z, L)
        y = mod(x, N)
        @test parent(y) === L
        @test x - y in N
        @test mod(y, N) == y
        coords = R isa Hecke.AbsNumFieldOrder ? pseudo_coordinates : coordinates
        @test coords(y) ==
              coords(mod(Hecke.elem_in_module(x),
                              Hecke.underlying_module(N)))
      end
      @test mod(x, Z) == x
      @test iszero(mod(x, L))
      @test iszero(mod(zero(Z), Z))
      @test_throws ArgumentError mod(x, inv(p)*L)
      @test_throws ArgumentError mod(x, Hecke.lattice(A, R, [B[3]]))
      AA = matrix_algebra(K, 2)
      @test_throws ArgumentError mod(x, Hecke.lattice(AA, R, basis(AA)))

      if R isa Hecke.AbsNumFieldOrder
        N = Hecke.lattice(A, R, [Hecke._pseudo_element(B[1], I)])
        y = mod(x, N)
        z = L(K(first(basis(I)))*B[1])
        @test mod(x + z, N) == y
        @test x - y in N
      end
    end
  end

  @testset "Residue vector spaces over PIDs" begin
    Kfun, t = rational_function_field(GF(3), "t")
    Rpoly = parent(numerator(t))
    Rinf = localization(Kfun, degree)
    for (R, K, p) in ((ZZ, QQ, ZZ(3)),
                      (Rpoly, Kfun, numerator(t)^2 + 1),
                      (Rinf, Kfun, Rinf(inv(t))))
      A = matrix_algebra(K, 2)
      B = basis(A)
      s = K(p)
      L = Hecke.lattice(A, R, Hecke.coordinates(A, [inv(s)*B[1], s*B[2]]);
                        is_basis_matrix = true)
      b = L.(basis(L))
      N = Hecke.lattice(A, R, [Hecke.elem_in_algebra(b[1] + b[2]),
                              Hecke.elem_in_algebra(p*b[2])])
      result = @inferred Hecke.quotient_vector_space(L, p)
      @test length(result) == 2
      V, f = result
      RtoF = Hecke.ring_map(f)
      result = @inferred Hecke.quotient_vector_space(L, N, p)
      @test length(result) == 2
      W, g = result
      RtoG = Hecke.ring_map(g)
      F, G = base_ring(V), base_ring(W)
      x = 5*b[1] - 4*b[2]
      c = R === Rpoly ? numerator(t) : R === Rinf ? Rinf((t + 1)/(t + 2)) : ZZ(5)

      @test dim(V) == 2 && dim(W) == 1
      @test order(F) == order(G) == (R === Rpoly ? 9 : 3)
      @test (@inferred f(x)) == V([F(2), F(2)])
      @test f(b[1]) == V([one(F), zero(F)])
      @test f(b[2]) == V([zero(F), one(F)])
      @test g(b[1]) == -g(b[2]) && !iszero(g(b[1]))
      @test iszero(g(b[1] + b[2]))
      for (Q, q, RtoH, D) in ((V, f, RtoF, p*L), (W, g, RtoG, N))
        @test q isa Hecke.AssociativeAlgebraLatticeMap
        @test (@inferred domain(q)) === L
        @test (@inferred codomain(q)) === Q
        @test !applicable(matrix, q)
        uq = @inferred Hecke.underlying_map(q)
        @test Hecke.ring_map(q) === Hecke.ring_map(uq)
        @test domain(uq) === Hecke.underlying_module(L)
        @test codomain(uq) === Q
        @test domain(RtoH) === R && codomain(RtoH) === base_ring(Q)
        @test (@inferred image(q, x)) == uq(Hecke.elem_in_module(x))
        @test q(x + b[1]) == q(x) + q(b[1])
        @test q(c*x) == RtoH(c)*q(x)
        @test iszero(q(p*x))
        @test (@inferred image(q)) === Q
        Dq = @inferred kernel(q)
        @test Dq == D
        @test algebra(Dq) === A && base_ring(Dq) === R
        @test Hecke.ambient_rank(Dq) == dim(A)
        @test all(iszero(q(L(a))) for a in basis(Dq))
        @test !(@inferred is_injective(q))
        @test (@inferred is_surjective(q))
        @test !(@inferred is_bijective(q))
        for y in (zero(Q), q(x), base_ring(Q)(1)*q(b[1]))
          z = @inferred preimage(q, y)
          @test parent(z) === L
          @test q(z) == y
          @test q(q \ y) == y
        end
        @test x - preimage(q, q(x)) in Dq
        @test iszero(preimage(q, zero(Q)))
        @test occursin("Homomorphism from an associative algebra lattice", sprint(show, MIME"text/plain"(), q))
        @test occursin(" -> ", sprint(show, MIME"text/plain"(), q))
        @test (@inferred show(IOBuffer(), MIME"text/plain"(), q)) === nothing
        @test (@inferred show(IOBuffer(), q)) === nothing

        Lequal = Hecke.lattice(A, R, basis(L))
        @test_throws ArgumentError q(Lequal(Hecke.elem_in_algebra(x)))
        @test_throws ArgumentError preimage(q, x)
        @test_throws ArgumentError Hecke.AssociativeAlgebraLatticeMap(Lequal, Q, uq)
        other_Q, = Hecke.quotient_vector_space(L, p)
        @test_throws ArgumentError preimage(q, zero(other_Q))
        @test_throws ArgumentError Hecke.AssociativeAlgebraLatticeMap(L, other_Q, uq)

        h = compose(id_hom(L), q)
        @test domain(h) === L && codomain(h) === Q
        @test h(x) == (id_hom(L)*q)(x) == q(x)
        first = hom(L, L, [b[1] + b[2], b[2]])
        @test compose(first, q)(x) == q(first(x))
        @test_throws ArgumentError compose(id_hom(Lequal), q)
      end
      @test Hecke.underlying_module(kernel(g)) === Hecke.underlying_module(N)
      for badp in (zero(R), one(R), p^2)
        @test_throws ArgumentError Hecke.quotient_vector_space(L, badp)
        @test_throws ArgumentError Hecke.quotient_vector_space(L, N, badp)
      end
    end
  end

  # Reduction commutes with multiplication between different lattices.
  @testset "Induced residue maps" begin
    F, t = rational_function_field(GF(3), "t")
    Rpoly, Rinf = parent(numerator(t)), localization(F, degree)
    K, _ = quadratic_field(-5)
    Rnum = maximal_order(K)
    P = first(prime_decomposition(Rnum, 3))[1]
    for (R, K, p, s) in ((ZZ, QQ, ideal(ZZ, 3), QQ(3)),
                        (Rpoly, F, ideal(Rpoly, numerator(t^2 + 1)), t^2 + 1),
                        (Rinf, F, ideal(Rinf, gen(Rinf)), inv(t)),
                        (Rnum, K, P, K(3)))
      A = matrix_algebra(K, 2)
      N = Hecke.lattice(A, R, basis(A))
      L = inv(s)*N
      m = Hecke.multiplication_map(L, N, s*one(A); side = :right)
      f, qL, qN = Hecke.quotient_vector_space(m, p)
      @test domain(qL) === L && domain(qN) === N
      @test base_ring(domain(f)) === base_ring(codomain(f))
      x = L(inv(s)*one(A))
      y = qN(m(x))
      @test !iszero(y) && f(qL(x)) == y
      @test preimage(f, y) == qL(x)

      m = Hecke.multiplication_map(N, s*one(A); side = :right)
      f, q, _ = Hecke.quotient_vector_space(m, p)
      @test iszero(f(q(N(one(A)))))
    end
  end

  @testset "Module quotients, torsion, and free parts" begin
    Kfun, t = rational_function_field(GF(3), "t")
    Rpoly = parent(numerator(t))
    Rinf = localization(Kfun, degree)
    for (R, K, p) in ((ZZ, QQ, ZZ(3)), (Rpoly, Kfun, numerator(t)),
                      (Rinf, Kfun, Rinf(inv(t))))
      A = matrix_algebra(K, 2)
      B = basis(A)
      L = Hecke.lattice(A, R, [B[1], B[2]])
      b = L.(basis(L))
      N = Hecke.lattice(A, R, [K(p)*B[1]])
      Q, q = @inferred quo(L, N)
      @test domain(q) === L && codomain(q) === Q
      @test image(q) === Q && kernel(q) == N
      @test Hecke.underlying_module(kernel(q)) === Hecke.underlying_module(N)
      @test !iszero(q(b[1])) && iszero(q(p*b[1]))
      @test !iszero(q(p*b[2]))
      @test q(2*b[1] + b[2]) == R(2)*q(b[1]) + q(b[2])
      @test !is_injective(q) && is_surjective(q) && !is_bijective(q)
      x = b[1] + p*b[2]
      z = @inferred preimage(q, q(x))
      @test parent(z) === L && q(z) == q(x)
      @test x - z in N
      @test image(q, x) == Hecke.underlying_map(q)(Hecke.elem_in_module(x))
      @test compose(id_hom(L), q)(x) == q(x)
      @test occursin("Homomorphism from an associative algebra lattice", sprint(show, MIME"text/plain"(), q))
      other_Q, other_q = quo(L, N)
      @test_throws ArgumentError preimage(q, other_q(x))
      @test_throws ArgumentError preimage(q, b[1])
      @test_throws ArgumentError q(N(K(p)*B[1]))
    end
  end

  @testset "Zero quotients and zero lattices" begin
    A = matrix_algebra(QQ, 2)
    L = Hecke.lattice(A, ZZ, basis(A)[1:2])
    Z = Hecke.zero_lattice(A, ZZ)
    for (M, N) in ((L, Z), (L, L), (Z, Z))
      Q, q = @inferred quo(M, N)
      @test domain(q) === M && codomain(q) === Q
      @test image(q) === Q && kernel(q) == N
      @test iszero(q(zero(M))) && iszero(preimage(q, zero(Q)))
      @test is_injective(q) == iszero(N)
      @test is_surjective(q) && is_bijective(q) == iszero(N)
      @test show(IOBuffer(), MIME"text/plain"(), q) === nothing
    end
    for (V, f) in (Hecke.quotient_vector_space(L, L, ZZ(3)),
                       Hecke.quotient_vector_space(Z, ZZ(3)),
                       Hecke.quotient_vector_space(Z, Z, ZZ(3)))
      M = domain(f)
      @test dim(V) == 0
      @test codomain(f) === V && image(f) === V
      @test kernel(f) == M
      @test iszero(f(zero(M))) && iszero(preimage(f, zero(V)))
      @test is_surjective(f) && is_injective(f) == iszero(M)
      @test is_bijective(f) == iszero(M)
      @test Hecke.ambient_rank(kernel(f)) == dim(A)
      @test show(IOBuffer(), MIME"text/plain"(), f) === nothing
    end
  end

  @testset "Delegated validation" begin
    A = matrix_algebra(QQ, 2)
    B = basis(A)
    L = Hecke.lattice(A, ZZ, B[1:2])
    larger = QQ(1//2)*L
    outside = Hecke.lattice(A, ZZ, [B[3]])
    other_A = matrix_algebra(QQ, 2)
    incompatible = Hecke.lattice(other_A, ZZ, basis(other_A)[1:2])
    for N in (larger, outside, incompatible)
      @test_throws ArgumentError quo(L, N)
      @test_throws ArgumentError Hecke.quotient_vector_space(L, N, ZZ(3))
    end
    for N in (Hecke.lattice(A, ZZ, [B[1]]),
              Hecke.lattice(A, ZZ, [B[1], 9*B[2]]))
      @test_throws ArgumentError Hecke.quotient_vector_space(L, N, ZZ(3))
    end
    K, t = rational_function_field(GF(3), "t")
    R = parent(numerator(t))
    C = matrix_algebra(K, 2)
    P = Hecke.lattice(C, R, basis(C))
    @test_throws ArgumentError quo(L, P)
    @test_throws ArgumentError Hecke.quotient_vector_space(L, P, ZZ(3))
    @test_throws ArgumentError Hecke.quotient_vector_space(L, numerator(t))
    @test_throws ArgumentError Hecke.quotient_vector_space(L, L, numerator(t))
  end
end

# Order lattices use backend quotients over PID and Dedekind coefficients.
@testset "Order lattice quotients" begin
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(R, ideal(R, 2, R(1 + a)))
  for (R, K) in ((ZZ, QQ), (R, K))
    A = matrix_algebra(K, 2)
    O = Hecke.AssociativeAlgebraOrders.order(lattice(A, R, basis(A)))
    V = Hecke.Amodule(A, matrix.(basis(A)))
    for W in (A, V)
      L = lattice(W, O, identity_matrix(K, dim(W)))
      if R !== ZZ
        C = I*Hecke.underlying_module(L)
        L = lattice(W, O, C)
      end
      N = 2*L
      Q, f = quo(L, N)
      @test base_ring(Q) === R
      @test codomain(f) === Q === codomain(Hecke.underlying_map(f))
      @test !(Q isa Hecke.AssociativeAlgebraLattice)
      @test image(f) === Q
      @test kernel(f) == N
      @test is_surjective(f)
      b = W isa Hecke.ModAlgAss ? W(fill(K(2), dim(W))) : 2*one(A)
      x = L(b)
      @test parent(f(x)) === Q
      @test f(x + x) == 2*f(x) == zero(Q)
      @test f(preimage(f, f(x))) == f(x)
      @test elem_type(Q) === typeof(f(x))
      @test parent(preimage(f, f(x))) === L
      @test compose(id_hom(L), f)(x) == f(x)
      @test_throws ArgumentError quo(L, Hecke.coefficient_lattice(N))
      if R === ZZ
        F, g = Hecke.quotient_vector_space(L, ZZ(3))
        @test base_ring(F) === codomain(Hecke.ring_map(g))
        @test F === codomain(Hecke.underlying_map(g))
        @test dim(F) == rank(L)
        @test g(x + x) == 2*g(x)
        @test iszero(3*g(x))
      else
        p = first(prime_decomposition(R, 3))[1]
        F, g = Hecke.quotient_vector_space(L, p)
        @test base_ring(F) === codomain(Hecke.ring_map(g))
        @test F === codomain(Hecke.underlying_map(g))
        @test dim(F) == rank(L)
        @test g(x + x) == 2*g(x)
        @test iszero(3*g(x))
        Np = lattice(W, O, p*Hecke.underlying_module(L))
        H, h = Hecke.quotient_vector_space(L, Np, p)
        @test H === codomain(Hecke.underlying_map(h))
        @test dim(H) == rank(L)
        @test h(x + x) == 2*h(x)
      end
    end
    for side in (:left, :twosided)
      L = lattice(A, O, basis(A); side)
      Q, f = quo(L, 3*L)
      x = L(one(A))
      @test base_ring(Q) === R
      @test Q === codomain(Hecke.underlying_map(f))
      @test kernel(f) == 3*L
      @test f(x + x) == 2*f(x)
    end
  end
end
