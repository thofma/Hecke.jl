import Hecke: divisor

@testset "Divisor class group" begin
  # Check the full group, representative maps and signed principal witnesses.
  function check_divisor_class(D, m)
    c = preimage(m, D)
    representative = m(c)
    @test preimage(m, representative) == c
    difference = D - representative
    @test is_principal(difference)
    ok, f = is_principal_with_data(difference)
    @test ok
    @test divisor(f) == difference
  end

  kx, x = rational_function_field(GF(5), :x; cached = false)
  ky, y = polynomial_ring(kx, :y; cached = false)

  @testset "Extended constants" begin
    F, _ = function_field(y^2 - 2; cached = false)
    G, m = Hecke._divisor_class_group(F)
    @test elementary_divisors(G) == [0]
    @test constant_field_degree(F) == 2
    @test abs(divexact(degree(m(G[1])), constant_field_degree(F))) == 1
    @test_throws InexactError m((ZZ(typemax(Int)) + 2) * G[1])

    P, _ = only(Hecke.prime_decomposition(finite_maximal_order(F),
                                          numerator(x)))
    @test divexact(degree(divisor(P)), constant_field_degree(F)) == 1
    check_divisor_class(divisor(P), m)
    check_divisor_class(trivial_divisor(F), m)
  end

  @testset "Places above infinity" begin
    F, _ = function_field(y^3 + 2*y - inv(x); cached = false)
    @test genus(F) == 0
    G, m = Hecke._divisor_class_group(F)
    @test elementary_divisors(G) == [0]
    Oinf = infinite_maximal_order(F)
    places = Hecke.prime_decomposition(Oinf, gen(base_ring(Oinf)))
    @test sort([degree(divisor(P)) for (P, _) in places]) == [1, 2]
    for (P, _) in places
      check_divisor_class(divisor(P), m)
    end
  end

  @testset "Noncyclic torsion" begin
    F, z = function_field(y^2 - x^3 + x; cached = false)
    G, m = Hecke._divisor_class_group(F)
    @test elementary_divisors(G) == [2, 4, 0]
    for i in 0:1, j in 0:3, k in -1:1
      c = G([i, j, k])
      @test preimage(m, m(c)) == c
    end

    P, _ = first(Hecke.prime_decomposition(finite_maximal_order(F),
                                           numerator(x^2 + 2)))
    D = -divisor(P)
    @test degree(D) <= -2
    translated = D + divisor(z + F(x))
    @test preimage(m, D) == preimage(m, translated)
    check_divisor_class(D, m)
    check_divisor_class(translated, m)
  end

  @testset "No rational place" begin
    kx, x = rational_function_field(GF(2), :x; cached = false)
    ky, y = polynomial_ring(kx, :y; cached = false)
    F, z = function_field(y^2 + y - 1 - x*(x + 1)//(x^3 + x + 1);
                          cached = false)
    Oinf = infinite_maximal_order(F)
    @test isempty(Hecke.prime_decomposition(Oinf, gen(base_ring(Oinf)), 1))
    Ofin = finite_maximal_order(F)
    for c in base_ring(kx)
      @test isempty(Hecke.prime_decomposition(Ofin, numerator(x - c), 1))
    end
    @test constant_field_degree(F) == 1
    G, m = Hecke._divisor_class_group(F)
    @test elementary_divisors(G) == [0]
    D = m(G[1])
    @test abs(degree(D)) == 1
    @test preimage(m, D) == G[1]
    check_divisor_class(D + divisor(z), m)
  end
end
