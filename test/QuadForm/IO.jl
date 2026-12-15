@testset "IO" begin
  Qx, x = polynomial_ring(QQ, "x", cached = false)
  f = x^2 - 2;
  K, a = number_field(f)
  D = matrix(K, 3, 3, [2, 0, 0, 0, 1, 0, 0, 0, 16]);
  gens = [[2, 0, 0], [2, 0, 0], [2, 2, 0], [a, a, 0], [a + 2, 1, 1//4], [3*a + 3, 3//2*a, 3//8*a]]
  L = quadratic_lattice(K, gens, gram = D)
  @test Hecke.to_hecke_string(L) isa String
  @test Hecke.to_magma_string(L) isa String

  Qx, x = polynomial_ring(QQ, "x")
  f = x^4-x^3-4*x^2+4*x+1
  K, a = number_field(f, "a", cached = false)
  Kt, t = polynomial_ring(K, "t")
  g = t^2+(a^3 - 1*a^2 - 4*a + 5)
  E, b = number_field(g, "b", cached = false)
  D = matrix(E, 3, 3, [(1), 0, 0, 0, (1), 0, 0, 0, (1)])
  gens = Vector{Hecke.RelSimpleNumFieldElem{AbsSimpleNumFieldElem}}[map(E, [(1), 0, 0]), map(E, [0, (1), 0]), map(E, [0, 0, (1)])]
  L = hermitian_lattice(E, gens, gram = D)
  @test Hecke.to_hecke_string(L) isa String
  @test Hecke.to_magma_string(L) isa String

  # For Zlattices
  B = matrix(QQ, 6, 7 ,[1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1]);
  G = matrix(QQ, 7, 7 ,[3, 2, 2, 2, 2, 2, 1, 2, 3, 2, 2, 2, 2, 1, 2, 2, 3, 2, 2, 2, 1, 2, 2, 2, 3, 2, 2, 1, 2, 2, 2, 2, 3, 2, 1, 2, 2, 2, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1]);
  L = integer_lattice(B, gram = G)

  @test Hecke.to_hecke_string(L) isa String
  @test Hecke.to_magma_string(L) isa String
  @test Hecke.to_sage_string(L) isa String
  @test Hecke.to_sage_string(dual(L)) isa String

end

@testset "IO round trips" begin
  # The code printed by to_hecke recreates the object: printing the result
  # again gives the same code. Printing without IO goes to stdout.
  function eval_code(s, name)
    m = Module()
    Core.eval(m, :(using Hecke))
    include_string(m, s)
    return Core.eval(m, name)
  end
  function to_stdout(f)
    mktemp() do path, io
      redirect_stdout(f, io)
      close(io)
      return read(path, String)
    end
  end

  Qx, x = polynomial_ring(QQ, "x"; cached = false)
  K, a = number_field(x^2 - 2, "a"; cached = false)
  # (a closure capturing a reassigned variable sees it as Any, and inferring
  # to_hecke for Any takes ~15 s: Lq is not reassigned)
  Lq = quadratic_lattice(K, [[1, 0], [0, 1//2]], gram = K[1 0; 0 a])
  s = Hecke.to_hecke_string(Lq; target = "M")
  M = eval_code(s, :M)
  @test Hecke.to_hecke_string(M; target = "M") == s
  @test to_stdout(() -> Hecke.to_hecke(Lq; target = "M")) == s

  # a dyadic ramified prime, where the genus symbol has norm valuations:
  # the genus of the hermitian lattice with Gram matrix diag(1, 2, a)
  Kt, t = polynomial_ring(K, "t"; cached = false)
  E, b = number_field(t^2 + 1, "b"; cached = false)
  p = prime_decomposition(maximal_order(K), 2)[1][1]
  g = genus(HermLat, E, p, [(0, 1, 1, 0), (2, 1, -1, 1), (4, 1, 1, 2)])
  G = HermGenus(E, 3, [g], Dict(zip(real_places(K), [1, 0])))
  io = IOBuffer()
  Hecke.to_hecke(io, G)
  s = String(take!(io))
  H = eval_code(s, :G)
  @test rank(H) == 3
  @test norm.(primes(H)) == norm.(primes(G)) == [2]
  # the generators of the prime ideals may change
  Hecke.to_hecke(io, H)
  noprimes(c) = filter(!startswith("ps = "), split(c, "\n"))
  @test noprimes(String(take!(io))) == noprimes(s)
  @test to_stdout(() -> Hecke.to_hecke(G)) == s

  L = integer_lattice(gram = ZZ[2;])
  s = "B = Matrix(QQ, 1, 1 ,[1])\nG = Matrix(QQ, 1, 1 ,[2])\n" *
      "L = IntegralLattice(G, B)\n"
  @test Hecke.to_sage_string(L) == s
  @test to_stdout(() -> Hecke.to_sage(L)) == s
  s = "B := Matrix(Rationals(), 1, 1 ,[1]);\n" *
      "G := Matrix(Rationals(), 1, 1 ,[2]);\nL := LatticeWithBasis(B, G);\n"
  @test Hecke.to_magma_string(L) == s
  @test to_stdout(() -> Hecke.to_magma(L)) == s
end
