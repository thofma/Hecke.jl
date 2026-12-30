@testset "collect" begin
  ZZ7 = residue_ring(ZZ, 7)[1]
  @test collect(ZZ7) == ZZ7.(0:6)
  ZZ7_fmpz = residue_ring(ZZ, ZZ(7))[1]
  @test collect(ZZ7_fmpz) == ZZ7_fmpz.(0:6)
  F7 = GF(7)
  @test collect(F7) == F7.(0:6)
end

@testset "#465" begin
  G, mG = unit_group(quo(ZZ, 8)[1]);
  H = collect(G)
  X = map(mG, H)
  @test H == map(x->preimage(mG, x), X)
end

@testset "primitive root" begin
  for T in [Int, BigInt, ZZRingElem]
    g = primitive_root(T(10))
    @test typeof(g) === T
    @test g^2 % 10 != 1
    g = primitive_root(T(1))
    @test g == 0
    g = primitive_root(T(2))
    @test g == 1
    g = primitive_root(T(4))
    @test g == 3
  end
  @test_throws ArgumentError primitive_root(8)
  @test_throws ArgumentError primitive_root(3*5)
  @test_throws ArgumentError primitive_root(8*5)
end

@testset "Linear congruence witnesses" begin
  # Exhaust the residue classes for coprime and noncoprime coefficients.
  for m in (5, 6), a in -m:m, b in 0:(m - 1)
    solutions = [x for x in 0:(m - 1) if mod(a*x - b, m) == 0]
    if isempty(solutions)
      @test_throws AssertionError Hecke.solvemod(ZZ(a), ZZ(b), ZZ(m))
    else
      @test mod(Hecke.solvemod(ZZ(a), ZZ(b), ZZ(m)), m) in solutions
    end
  end
end

@testset "Residue unit group images" begin
  # Compare the forward map with direct enumeration for both residue backends.
  for m in (4, 8, 25, 40), T in (Int, ZZRingElem)
    R = residue_ring(ZZ, T(m))[1]
    G, to_units = Hecke.UnitGroup(R)
    expected = [R(n) for n in 0:m-1 if gcd(n, m) == 1]
    @test order(G) == length(expected)
    @test issetequal([to_units(g) for g in G], expected)
  end
end
