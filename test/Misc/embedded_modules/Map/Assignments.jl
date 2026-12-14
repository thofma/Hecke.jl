# Assignments on projective generators descend exactly when relations vanish.
@testset "Dedekind module assignments" begin
  function test_module_assignments(R, K, I)
    U = fractional_ideal(ideal(R, one(R)))
    M = Hecke.embedded_module(R, K,
          pseudo_matrix(R, identity_matrix(K, 2), [I, U]))
    gs = Hecke.EmbeddedModules._assignment_generators(M)
    ps = [x => 2*x for x in gs]
    push!(ps, (gs[1] + gs[end]) => 2*(gs[1] + gs[end]))
    f = hom(M, M, ps)
    @test domain(f) === M && codomain(f) === M
    @test image(f) == 2*M
    @test iszero(rank(kernel(f))) && is_injective(f)
    for x in gs
      @test f(x) == 2*x
      @test f(preimage(f, f(x))) == f(x)
    end
    values = [sum(Hecke.ambient_coordinates(x)) for x in gs]
    h = hom(M, K, [x => y for (x, y) in zip(gs, values)])
    @test h(zero(M)) == zero(K)
    for x in gs, y in gs
      @test h(x + y) == h(x) + h(y)
      @test h(R(2)*x) == 2*h(x)
    end
    V, pi = quo(M, I*M)
    torsion_map = hom(M, V, [x => pi(x) for x in gs])
    for x in gs
      @test torsion_map(x) == pi(x)
    end
    k = findfirst(x -> !iszero(pi(x)), gs)
    @test k !== nothing
    bad_torsion = [x => pi(x) for x in gs]
    push!(bad_torsion, gs[1] => pi(gs[1]) + pi(gs[k]))
    @test_throws ArgumentError hom(M, V, bad_torsion)
    @test_throws ArgumentError hom(M, M, [zero(M) => zero(M)])
    @test_throws ArgumentError hom(M, K,
      [gs[1] => values[1], gs[1] => values[1] + 1])
    bad = [x => y for (x, y) in zip(gs, values)]
    push!(bad, gs[1] => values[1] + 1)
    @test_throws ArgumentError hom(M, K, bad)
    bad_relations = [x => y for (x, y) in zip(gs, values)]
    bad_relations[1] = gs[1] => values[1] + 1
    @test_throws ArgumentError hom(M, K, bad_relations)
    bad = copy(ps)
    push!(bad, gs[1] => zero(M))
    @test_throws ArgumentError hom(M, M, bad)
    @test_throws ArgumentError hom(M, K, [gs[1] => one(ZZ)])
    N = Hecke.embedded_module(R, K, identity_matrix(K, 1))
    @test_throws ArgumentError hom(M, M,
      [first(Hecke.EmbeddedModules._assignment_generators(N)) => zero(M)])
    Z = Hecke.zero_embedded_module(R, K, 2)
    z = hom(Z, M, Pair[])
    @test iszero(z(zero(Z))) && iszero(rank(kernel(z)))
    @test hom(Z, K, Pair[])(zero(Z)) == zero(K)
  end
  K, a = quadratic_field(-5)
  R = maximal_order(K)
  I = fractional_ideal(ideal(R, 2, R(1 + a)))
  test_module_assignments(R, K, I)
  R = maximal_order(Hecke.GenOrd(ZZ, K))
  test_module_assignments(R, K,
    fractional_ideal(first(prime_decomposition(R, ZZ(2)))[1]))
  kt, t = rational_function_field(GF(5), :t; cached = false)
  K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]); cached = false)
  for R in (finite_maximal_order(K), infinite_maximal_order(K))
    p = base_ring(R)(R === finite_maximal_order(K) ? t : inv(t))
    I = fractional_ideal(first(prime_decomposition(R, p))[1])
    test_module_assignments(R, K, I)
  end
end
