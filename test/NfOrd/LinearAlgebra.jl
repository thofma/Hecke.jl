@testset "Linear algebra" begin

  @testset "Determinants over orders" begin
    # Check reconstruction against the diagonal product and two-term formula.
    K, a = quadratic_field(-1)
    O = maximal_order(K)
    N = ZZ(2)^80
    for b in (N, -N, N*a, -N*a)
      b = O(b)
      @test det(O[b 0; 0 1]) == b
      M = O[1 1; b 1]
      @test det(M) == one(O) - b
      swap_rows!(M, 1, 2)
      @test det(M) == b - one(O)
      @test iszero(det(O[b b; 1 1]))
    end
    @test det(zero_matrix(O, 0, 0)) == one(O)
    @test_throws DomainError det(zero_matrix(O, 0, 2))

    p = next_prime(Hecke.p_start)
    _, x = QQ[:x]
    L, z = number_field(x^2 + p; cached = false)
    R = equation_order(L)
    @test det(R[0 z; 1 1]) == -R(z)

    L, z = number_field(x^2 + ZZ(p)^2; cached = false)
    R = order(L, [one(L), z//p]; is_basis = true)
    @test is_index_divisor(R, p)
    @test det(R[0 z//p; 1 1]) == -R(z//p)

    R = order(K, [one(K), 2a]; is_basis = true)
    @test det(R[0 2a; 1 1]) == -R(2a)
    L, z = number_field(x^2 + 1//4; cached = false)
    R = order(L, [one(L), 2z]; is_basis = true)
    @test det(R[0 2z; 1 1]) == -R(2z)
  end

  @testset "Strong echelon forms over order quotients" begin
    # Enumerate row spans and the submodules with an initial zero block.
    K, a = quadratic_field(-1)
    O = maximal_order(K)

    function row_span(A, scalars, rows = 1:nrows(A))
      R = base_ring(A)
      span = Set([ntuple(_ -> zero(R), ncols(A))])
      for i in rows
        is_zero_row(A, i) && continue
        span = Set(ntuple(j -> v[j] + s*A[i, j], ncols(A))
                   for v in span for s in scalars)
      end
      return span
    end

    for m in (2, 5, 6)
      R, q = quo(O, m*O)
      scalars = [q(O(u+v*a)) for u in 0:m-1 for v in 0:m-1]
      b = q(O(m == 5 ? 2+a : 1+a))
      for A in (R[b 1 0], R[0 b 1], R[b 1; 0 b])
        for strategy in (:split, :no_split), shape in (:upperright, :lowerleft)
          H = strong_echelon_form(A, shape, strategy)
          B = if shape == :upperright
            H
          else
            Hecke.reverse_rows(Hecke.reverse_cols(H))
          end
          C = shape == :upperright ? A : Hecke.reverse_cols(A)
          @test is_upper_triangular(B)
          expected = row_span(C, scalars)
          for j in 1:ncols(B)+1
            filtered = Set(v for v in expected
                           if all(iszero(v[k]) for k in 1:j-1))
            @test row_span(B, scalars, j:nrows(B)) == filtered
          end
        end
      end
      @test det(R[0 b; 1 1]) == -b
    end
  end

  @testset "Dixon solve" begin
    Qx, x = QQ["x"]
    K, a = number_field(x^3 + 3)
    A = rand(matrix_space(K, 4, 4), 10:100)
    while iszero(det(A))
      A = rand(matrix_space(K, 4, 4), 10:100)
    end
    b = rand(matrix_space(K, 4 ,1), 10:100)
    @test A * Hecke._solve_dixon(A, b) == b
  end

  @testset "Pseudo matrices" begin
    Qx, x = polynomial_ring(QQ, "x")

    @testset "Expanded integer row lattices" begin
      # Expand each pseudo-row by a Z-basis of its coefficient ideal.
      K, a = quadratic_field(-5)
      O = maximal_order(K)
      I = fractional_ideal(O, ideal(O, 2, O(1+a)))
      C = [I*K(1//2), fractional_ideal(O, one(O)), I]

      function expanded_rows(P)
        mat = matrix(P)
        local d = degree(base_ring(P))
        rows = zero_matrix(QQ, d*nrows(mat), d*ncols(mat))
        for i in 1:nrows(mat)
          for (k, b) in enumerate(basis(coefficient_ideals(P)[i]))
            for j in 1:ncols(mat)
              v = b*mat[i, j]
              for l in 1:d
                rows[(i-1)*d+k, (j-1)*d+l] = coeff(v, l-1)
              end
            end
          end
        end
        return rows
      end

      for last_entry in (one(K), 3a)
        A = K[1//3 a; 2//3 2a; 1 last_entry]
        P = pseudo_matrix(A, C)
        L = expanded_rows(P)
        for shape in (:upperright, :lowerleft)
          H, U = pseudo_hnf_with_transform(P, shape)
          @test matrix(H) == U*A
          @test !iszero(det(U))
          for Q in (H, pseudo_hnf(P, shape))
            W = expanded_rows(Q)
            D = lcm(denominator(L), denominator(W))
            @test hnf(change_base_ring(ZZ, D*L)) ==
                  hnf(change_base_ring(ZZ, D*W))
          end
        end
      end
    end

    @testset "Base ring is set by construction" begin
      K, a = quadratic_field(5)
      Kt, t = polynomial_ring(K, :t)
      L, b = number_field(t^2 + 1, :b)
      for O in (maximal_order(K), equation_order(K), maximal_order(L))
        F = Hecke.nf(O)
        I = F(1)*O
        M = identity_matrix(F, 2)
        C = [I, I]
        P = pseudo_matrix(M, C)
        for Q in (P, pseudo_matrix(O, M, C),
                  Hecke.PMat{elem_type(F), typeof(I)}(M, C),
                  Hecke.PMat{elem_type(F), typeof(I)}(O, M, C),
                  pseudo_matrix(M, [ideal(O, 1), ideal(O, 1)]))
          @test Q.base_ring === O
          @test base_ring(Q) === O
        end

        Z = pseudo_matrix(O, zero_matrix(F, 0, 2), typeof(I)[])
        for Q in (P, Z, pseudo_matrix(O, zero_matrix(F, 0, 0), typeof(I)[]))
          @test base_ring(deepcopy(Q)) === O
          @test base_ring(sub(Q, 1:0, 1:ncols(Q))) === O
          @test base_ring(vcat(Q, Q)) === O
          @test base_ring(hcat(Q, Q)) === O
          for shape in (:upperright, :lowerleft)
            H, _ = pseudo_hnf_with_transform(Q, shape)
            @test base_ring(H) === O
          end
        end
        @test base_ring(pseudo_hnf(Z, :lowerleft)) === O
        @test base_ring(vcat(P, Z)) === O
        @test_throws ArgumentError pseudo_matrix(zero_matrix(F, 0, 2), typeof(I)[])
        @test_throws ArgumentError Hecke.PMat{elem_type(F), typeof(I)}(zero_matrix(F, 0, 2), typeof(I)[])
        Q = deepcopy(P)
        Hecke.matrix(Q)[1, 1] = F(2)
        @test Hecke.matrix(P)[1, 1] == one(F)
        copies = deepcopy([P, P])
        @test copies[1] === copies[2]
        @test copies[1] !== P
      end
      O, R = maximal_order(K), equation_order(K)
      I = K(1)*R
      @test_throws ArgumentError pseudo_matrix(O, K[1;;], [I])
    end

    # Compute a pseudo-hnf of a matrix over Z and check result against the HNF

    K,  a = number_field(x - 1, "a")
    O = maximal_order(K)

    A =
    [ 154830247 724968499 442290149 700116640 313234502;
      384015369 193254623 792471850 452111534 717477652;
      816720700 46054709 339475042 389090910 103149313;
      104945689 475264799 821863415 806964485 676397437;
      281047486 709449227 590950934 18224679 295696061]

    Ahnf =
    [ 1 0 0 0 34095268312495604433062164807036095571620397;
      0 1 0 0 18160914505139254049490851505162505507397915;
      0 0 1 0 37265321283634252189185025806030875371477390;
      0 0 0 1 2276874339297612770861218322365243729516503
      0 0 0 0 37684868701591492337245802520684209569420259]

    de = ZZRingElem(37684868701591492337245802520684209569420259)
    AoverO = matrix_space(O, 5, 5)(map(O, A))

    Apm = Hecke.pseudo_matrix( AoverO, [(O(1)*O)::Hecke.AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem} for i in 1:5])

    d = numerator(det(Apm))

    Apseudohnf = Hecke.pseudo_hnf_mod(Apm, d)

    z = Apseudohnf.matrix

    for i in 1:nrows(z)
      Hecke.mul_row!(z, i, K(norm(Apseudohnf.coeffs[i])))
    end

    zinZ = matrix_space(ZZ, 5, 5)(map(zz -> numerator(coordinates(O(zz))[1]), z.entries))
    c = parent(zinZ)(Ahnf) - zinZ

    @test all([ mod(c[i,j], de) == 0 for i in 1:5, j in 1:5])

    B = Hecke.pseudo_matrix(matrix(K, [1 1; 1 1; 1 0]), [ ideal(O, K(1)), ideal(O, K(QQFieldElem(1, 2))), ideal(O, K(1)) ])

    Bhnf = pseudo_hnf(B, :lowerleft, true)

    @test Bhnf.matrix == matrix(K, [0 0; 1 0; 1 1])

    # Construct random pseudo-matrices over different fields and check if the
    # pseudo hermite normal form span the same module

    @testset "Q[x]/x^$i - 10)" for i in 2:5
      K,  a = number_field(x^i - 10, "a")
      O = maximal_order(K)
      #println("  Testing over field $(x^i - 10)")

      for j in 1:1
        l = rand(10:20) - i + 1
        ll = rand(1:20)
        z = rand(matrix_space(O, l, l), ZZRingElem(2)^ll)
        #println("    $l x $l matrix with $ll bits")
        cc = AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}[ideal(O, 1) for i in 1:l]
        pm = Hecke.pseudo_matrix(z, cc)
        d = det(pm)
        ppm = Hecke.pseudo_hnf(pm)
        @test Hecke._spans_subset_of_pseudohnf(pm, ppm)
        @test d == det(ppm)
        ppmkb, trafo = Hecke.pseudo_hnf_kb_with_transform(pm)
        @test Hecke._spans_subset_of_pseudohnf(pm, ppmkb)
        @test ppmkb.matrix == trafo*pm.matrix
      end
    end

    @testset "Non-simple absolute number fields (issue #2634)" begin
      # pseudo_matrix only special-cased AbsSimpleNumField when converting
      # an all-integral coefficient vector to fractional ideals, so for a
      # non-simple field the integral ideals were stored unconverted and
      # pseudo_hnf_kb! later failed to convert a fractional ideal back
      # into that slot.
      L, = number_field([x^2 - 2, x^2 - 5])
      OL = maximal_order(L)
      P = prime_decomposition(OL, 11)[1][1]

      c = [1 * OL, 1 * OL, P, 1 * OL]
      @test eltype(c) == Hecke.AbsNumFieldOrderIdeal{AbsNonSimpleNumField, AbsNonSimpleNumFieldElem}

      pm = pseudo_matrix(identity_matrix(L, 4), c)
      @test eltype(pm.coeffs) <: Hecke.AbsNumFieldOrderFractionalIdeal

      pm2 = pseudo_matrix(identity_matrix(L, 4), [fractional_ideal(OL, I) for I in c])
      @test pm == pm2

      @test pseudo_hnf(pm, :lowerleft) == pseudo_hnf(pm2, :lowerleft)
    end

    @testset "Field towers" begin
      f = x^2 + 36*x + 16
      K,  a = number_field(f, "a")
      Ky, y = K["y"]
      g = y^3 - 51*y^2 + 30*y - 28
      L, b = number_field(g, "b")

      t = rand(-1000:1000, 3, 3)
      PM = Hecke.pseudo_matrix(matrix(K, t))
      G, U = Hecke.pseudo_hnf_kb_with_transform(PM)
      @test Hecke._spans_subset_of_pseudohnf(PM, G)
      @test !iszero(det(U))
      @test G.matrix == U*PM.matrix

      G2, U2 = Hecke.pseudo_hnf_kb_with_transform(PM, :lowerleft)
      @test Hecke._spans_subset_of_pseudohnf(PM, G2, shape = :lowerleft)
      @test !iszero(det(U2))
      @test G2.matrix == U2*PM.matrix

      Lz, z = L["z"]
      h = z^2 + 4*z + 10
      M, c = number_field(h, "c")
      PN = Hecke.pseudo_matrix(matrix(L, t))
      H, V = Hecke.pseudo_hnf_kb_with_transform(PN)
      @test Hecke._spans_subset_of_pseudohnf(PN, H)
      @test !iszero(det(V))
      @test H.matrix == V*PN.matrix

      H2, V2 = Hecke.pseudo_hnf_kb_with_transform(PN, :lowerleft)
      @test Hecke._spans_subset_of_pseudohnf(PN, H2, shape = :lowerleft)
      @test !iszero(det(V2))
      @test H2.matrix == V2*PN.matrix
    end

    @testset "in span" begin
      K,  a = number_field(x^3 - 10, "a")
      O = maximal_order(K)
      ideals = AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}[]
      p = 2
      while length(ideals) < 5
        ideals = union(ideals, prime_decomposition(O, p))
        p = next_prime(p)
      end
      A = Hecke.pseudo_matrix(one(matrix_space(O, 5, 5)), [ p for (p, e) in ideals ])
      v = [ K(rand(p, 100)) for (p, e) in ideals ]
      @test Hecke._in_span(v, A)[1]

      K,  a = number_field(x, "a")
      O = maximal_order(K)
      A = Hecke.pseudo_matrix(matrix(O, map(O, [ 1 2 3 4; 0 7 8 9; 0 0 11 12; 0 0 0 13 ])), [ O(1)*O for i = 1:4 ])
      @test Hecke._in_span(map(K, [1, 2, 3, 4]), A)[1]
      @test Hecke._in_span(map(K, [5, 6, 7, 8]), A)[1] == false
    end
    @testset "emptiness" begin
      K, a = quadratic_field(-5)
      O = maximal_order(K)
      ide = fractional_ideal(O, one(O))
      pmat00 = pseudo_matrix(O, identity_matrix(K, 0), typeof(ide)[])
      pmat02 = pseudo_matrix(O, matrix(K, 0, 2, []), typeof(ide)[])
      pmat20 = pseudo_matrix(matrix(K, 2, 0, []), [ide, ide])
      pmat11 = pseudo_matrix(identity_matrix(K, 1), [ide])
      pmat23 = pseudo_matrix(matrix(K, 2, 3, [1, 2, 3, a, 2*a, 3*a]), [ide, ide])
      @test is_empty(pmat00)
      @test is_empty(pmat02)
      @test is_empty(pmat20)
      @test !is_empty(pmat11)
      @test !is_empty(pmat23)
      @test isempty(pmat00)
      @test isempty(pmat02)
      @test isempty(pmat20)
      @test !is_empty(pmat11)
      @test !is_empty(pmat23)

      @test sprint(show, pmat00) isa String
      @test sprint(show, pmat02) isa String
      @test sprint(show, pmat20) isa String

    end
  end

  @testset "rand" begin
    R, x = polynomial_ring(QQ, "x")
    K, a = number_field(x, "a")
    O = maximal_order(K)
    I = Hecke.AbsSimpleNumFieldOrderFractionalIdeal(ideal(O, O(2)), ZZRingElem(2))
    @assert I isa Hecke.AbsSimpleNumFieldOrderFractionalIdeal
    J = numerator(I)
    @assert J isa Hecke.AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}

    for (T, E) in (I => AbsSimpleNumFieldElem, J => Hecke.AbsSimpleNumFieldOrderElem)
      m = make(T, 3)
      @test all(x -> x isa E,
                (rand(T, 3), rand(rng, T, 3), rand(m), rand(rng, m)))
      @test rand(m, 3) isa Vector{E}
      @test reproducible(T, 3)
      @test reproducible(m)
    end
  end

  # issue 859
  Qx, x = polynomial_ring(QQ, "x");
  K, a = number_field(x^2 + 1, "a", cached = false);
  M = matrix(K, 1, 3, [5*a, 3*a, 0])
  pm = pseudo_hnf(pseudo_matrix(M), :lowerleft)
  @test Hecke._spans_subset_of_pseudohnf(pm, pm, shape = :lowerleft)
  M = matrix(K, 1, 3, [0, 0, 3*a])
  pm = pseudo_hnf(pseudo_matrix(M), :lowerleft)
  @test Hecke._spans_subset_of_pseudohnf(pm, pm, shape = :upperright)

  Qx, x = polynomial_ring(QQ, "x")
  f = x - 1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2 + 1
  E, b = number_field(g, "b", cached = false)
  gens = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [-6*b + 7, 37//2*b + 21//2, -3//2*b + 5//2]), map(E, [b + 2, 1, 0])]
  pm = pseudo_hnf(pseudo_matrix(matrix(gens)), :lowerleft)
  @test Hecke._spans_subset_of_pseudohnf(pm, pm, shape = :lowerleft)

  # issue 1112
  K, a = cyclotomic_real_subfield(8, "a");
  Kt, t = K["t"];
  E, b = number_field(t^2 - a * t + 1, "b");
  V = hermitian_space(E, gram_matrix(root_lattice(:E, 8)));
  L = lattice(V);
  L2 = dual(L);
  M = pseudo_matrix(L2)
  H = pseudo_hnf(M, :lowerleft)
  @test all(is_one, H.coeffs)
  @test is_one(H.matrix)

  # bit sizes of the ideals and entries of a pseudo matrix
  let
    Qx, x = QQ["x"]
    K, a = number_field(x^2 + 5, "a")
    OK = maximal_order(K)
    pm = pseudo_matrix(matrix(K, 2, 2, [1, 0, 0, a//2]),
                       [fractional_ideal(OK, 1*OK), fractional_ideal(OK, 3*OK)])
    @test Hecke._bit_sizes(pm) == ["1" "1 1" "1 1" "0"; "2" "4 1" "0" "1 2"]
  end
end
