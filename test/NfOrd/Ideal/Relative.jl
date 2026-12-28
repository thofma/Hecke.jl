@testset "Ideals under maps" begin
  Qx, x = polynomial_ring(QQ, "x")

  @testset "Minimum" begin
    k, = number_field(x^2 - 2);
    K, = number_field(x^4 - 144 * x^2 - 7938);
    f = hom(k, K, 1//81 * gen(K)^2 - 8//9);
    P = prime_decomposition(maximal_order(K), 7)[1][1]
    mP = minimum(f, P)
    @test norm(mP) == 7
  end
end

@testset "Prime contraction and norm to the Gaussian integers" begin
  # In Q(zeta_8)/Q(i), the primes over 2 and 5 have residue degrees 1 and 2.
  k, a = quadratic_field(-1; cached = false)
  K, z = cyclotomic_field(8)
  f = hom(k, K, z^2)
  Ok, OK = maximal_order(k), maximal_order(K)
  for (p, d) in ((2, 1), (5, 2))
    for (P, _) in prime_decomposition(OK, p)
      b = p == 2 ? 1 + a : (OK(f(2 + a)) in P ? 2 + a : 2 - a)
      Q = ideal(Ok, Ok(b))
      @test minimum(f, P) == Q
      @test norm(f, P) == Q^d
      @test Hecke.intersect_prime(f, P) == Q
    end
  end
end
