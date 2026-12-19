module FactorFF
using ..Hecke

function _isomorphic_separable_extension(F::Generic.AbsSimpleFunctionField{<:FinFieldElem})
  @assert !Hecke._is_separable(F)
  f = defining_polynomial(F)
  K = base_ring(f)
  # K = k(t)
  d = lcm(denominator.(coefficients(f)))
  fint = map_coefficients(numerator, d * f; cached = false)
  R = base_ring(fint)
  Rxy, (x, y) = polynomial_ring(R, [:x, :y]; cached = false)
  fintbiv = map_coefficients(c -> c(y), fint)(x)
  # new do the switcheroo
  # this is in R[y][x] = R[x, y]
  gint = fintbiv(gen(base_ring(fint)), gen(parent(fint)))
  g = map_coefficients(base_ring(F), gint)
  FF, FFprim = function_field(g, :b; cached = false)
  # now the maps ...
  FtoFF = function(a)
    anum = numerator(a)
    aden = denominator(a) # parent(aden) == R
    abiv = (map_coefficients(c -> c(y), anum)(x))
    abivswap = abiv(gen(base_ring(fint)), FFprim)/aden(FFprim)
    return abivswap::typeof(a)
  end

  FFtoF = function(b)
    bnum = numerator(b)
    bden = denominator(b) # parent(aden) == R
    bbiv = (map_coefficients(c -> c(y), bnum)(x))
    bbivswap = bbiv(gen(base_ring(fint)), gen(F))/bden(gen(F))
    return bbivswap::typeof(b)
  end

  for i in 1:10
    a = rand(F, 0:5)
    b = rand(F, 0:5)
    @assert FtoFF(a * b) == FtoFF(a) * FtoFF(b)
    @assert FFtoF(FtoFF(a)) == a
  end
  return FF, FtoFF, FFtoF
end

function Hecke.norm(f::PolyRingElem{<: Generic.AbsSimpleFunctionFieldElem})
  K = base_ring(f)
  n = degree(f)*degree(K)
  p = characteristic(K)
  # Recovering a norm of degree n from power sums divides by 1 through n.
  if n > 0 && (iszero(p) || p > n) &&
     is_monic(f) && !iszero(constant_coefficient(f))
    P = polynomial_to_power_sums(f, n)
    PQ = elem_type(base_field(K))[tr(x) for x in P]
    return power_sums_to_polynomial(PQ)
  end

  R, _ = polynomial_ring(base_field(K), :x; cached = false)
  S, _ = polynomial_ring(R, :a; cached = false)
  # Take the resultant in the field generator, with the coefficients of
  # f written in its power basis. This also works in small characteristic.
  g = defining_polynomial(K)
  g = change_base_ring(R, divexact(g, leading_coefficient(g)); parent = S)
  h = S([R([coeff(coeff(f, i), j) for i in 0:degree(f)])
         for j in 0:degree(K)-1])
  return resultant(g, h)
end

function from_mpoly(f::MPolyRingElem, S::PolyRing{<:Generic.RationalFunctionFieldElem})
  @assert ngens(parent(f)) == 2
  @assert base_ring(f) == base_ring(base_ring(S))
  R = parent(numerator(gen(base_ring(S))))
  @assert isa(R, PolyRing)
  F = Hecke.zeros_array(R, degree(f, 1) + 1)
  for (c, e) = zip(coefficients(f), exponent_vectors(f))
    setcoeff!(F[e[1]+1], e[2], c)
  end
  o = one(parent(F[1]))
  return S(map(x->base_ring(S)(x//o), F))
end

function to_mpoly(f::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  Pf = parent(f)
  R, r = polynomial_ring(base_ring(base_ring(f)), 2)
  d = is_zero(f) ? one(R) : lcm(map(denominator, coefficients(f)))
  Fc = MPolyBuildCtx(R)
  for i=0:degree(f)
    c = numerator(coeff(f, i)*d)
    for j=0:degree(c)
      push_term!(Fc, coeff(c, j), [i,j])
    end
  end
  return finish(Fc)
end

function Hecke.factor_absolute(f::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  Pf = parent(f)
  lf = factor_absolute(to_mpoly(f))

  la = Any[from_mpoly(lf[1], Pf)]
  for (gh, v) = lf[2:end]
    g = gh[1]
    h = gh[2]
    k = base_ring(g)
    kt, t = rational_function_field(k, base_ring(Pf).S, cached = false)
    ktx, x = polynomial_ring(kt, symbols(Pf)[1], cached = false)
    push!(la, [from_mpoly(g, ktx), from_mpoly(h, ktx)]=>v)
  end
  return la
end

function Hecke.is_absolutely_irreducible(f::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  degree(f) <= 0 && return false
  # Units in the coefficient field must not become extra polynomial factors.
  f = divexact(f, leading_coefficient(f))
  return is_absolutely_irreducible(to_mpoly(f))
end

function Hecke.factor(F::Generic.AbsSimpleFunctionField{T, U}, f::Generic.Poly{<:Generic.RationalFunctionFieldElem{T, U}}) where {T, U}
  return factor(map_coefficients(F, f, cached = false))
end

# squarefree factorization a la Trager-Gianni

function _induced_derivation(a::Generic.AbsSimpleFunctionFieldElem)
  # Given F/k(T), extend the non-trivial deriviation from k(T) to F
  # see Gianni-Trager, Prop. 11.
  #
  # TODO: improve this by caching the extension to the primitive element
  f = minpoly(a)
  b = -((map_coefficients(derivative, f)))(a)/(derivative(f)(a))
  return b
end

function _induced_derivation(f::PolyRingElem{<:Generic.AbsSimpleFunctionFieldElem})
  # Gianni-Trager, Ex. 4
  return  map_coefficients(_induced_derivation, f; parent = parent(f))
end

function Hecke.factor_squarefree(f::PolyRingElem{<:Generic.AbsSimpleFunctionFieldElem})
  if characteristic(base_ring(f)) == 0
    return Hecke.Nemo._factor_squarefree_char_0(f)
  end
  if Hecke._is_separable(base_ring(f))
    return _factor_squarefree_sep_ext(f)
  end
  FF, FtoFF, FFtoF = _isomorphic_separable_extension(base_ring(f))
  ff = map_coefficients(FtoFF, f; cached = false)
  fa = _factor_squarefree_sep_ext(ff)
  D = Dict{typeof(f), Int}((map_coefficients(FFtoF, q; parent = parent(f)), e) for (q, e) in fa)
  return Fac(map_coefficients(FFtoF, unit(fa); parent = parent(f)), D)
end

function _factor_squarefree_sep_ext(f::PolyRingElem{<:Generic.AbsSimpleFunctionFieldElem})
  @req Hecke._is_separable(base_ring(f)) "Defining polynomial must be separable"
  D = Dict{typeof(f), Int}()
  un = leading_coefficient(f)
  f = divexact(f, leading_coefficient(f))
  p = characteristic(base_ring(f))
  C = gcd(f, derivative(f), _induced_derivation(f))
  B = divexact(f, C)
  R = Tuple{typeof(f), Int}[]
  i = 1
  while !is_unit(B)
    _B = B
    B = gcd(C, _B)
    C = divexact(C, B)
    P = divexact(_B, B)
    D[P] = i
    i += 1
  end
  delete!(D, one(f))
  R = Fac(parent(f)(un), D)
  k = i - 1
  if degree(C) == 0
    return R
  end
  h = Hecke.absolute_frobenius_inverse(C)
  Hecke.AbstractAlgebra.mulpow!(R, factor_squarefree(h), Int(p))
  return R
end

function Hecke.is_squarefree(f::PolyRingElem{<:Generic.AbsSimpleFunctionFieldElem})
  if characteristic(base_ring(f)) == 0
    return is_unit(gcd(f, derivative(f)))
  end
  return all(e == 1 for (_, e) in factor_squarefree(f))
end

function Hecke.factor(f::Generic.Poly{<:Generic.AbsSimpleFunctionFieldElem})
  if !Hecke._is_separable(base_ring(f))
    FF, FtoFF, FFtoF = _isomorphic_separable_extension(base_ring(f))
    return Hecke.AbstractAlgebra.Generic._transport_factor(factor, f, FtoFF, FFtoF)
  end
  return _factor_assume_separable(f)
end

function _factor_assume_separable(f::Generic.Poly{<:Generic.AbsSimpleFunctionFieldElem})
  lc = leading_coefficient(f)
  f = divexact(f, lc)
  fsqf = factor_squarefree(f)
  res = Fac(one(f), Dict{typeof(f), Int}())
  for (p, e) in fsqf
    D = _factor_assume_squarefree_and_separable(p)
    Hecke.AbstractAlgebra.mulpow!(res, D, e)
  end
  Hecke.AbstractAlgebra.mulpow!(res, parent(f)(lc), 1)
  return res
end

# Trager, Algebraic Factoring and Rational Function Integration (1976).
function _factor_assume_squarefree_and_separable(f::Generic.Poly{<:Generic.AbsSimpleFunctionFieldElem})
  @assert is_monic(f)
  x = gen(parent(f))
  K = base_ring(f)
  a = gen(K)
  t = K(gen(base_field(K)))
  shift = zero(K)
  g, N = f, norm(f)
  # A pair of roots from different embeddings forbids at most one
  # multiplier of a. Powers of t give distinct multipliers in every
  # characteristic.
  while !is_squarefree(N)
    shift = iszero(shift) ? a : t*shift
    g = evaluate(f, x - shift)
    N = norm(g)
  end

  fN = factor(N)
  # We are reconstructing the monic polynomial g and the gcds below are monic.
  D = Fac(one(parent(f)), Dict((gcd(map_coefficients(K, p; parent = parent(f)),
                                   g)(x + shift), k) for (p, k) in fN))
  return D
end

#TODO: don't think this strategy is optimal, but it works...
function Hecke.splitting_field(f::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  f = divexact(f, gcd(f, derivative(f)))

  lf = factor(f)
  lf = [x for (x, _) in lf if degree(x) > 1]
  if length(lf) == 0
    return base_ring(f)
  end

  while true
    G, b = function_field(lf[1], "b", cached = false)
    if length(lf) == 1 && degree(G) < 3
      return G
    end

    f = prod(lf)

    GT, t = polynomial_ring(G, cached = false)
    g = divexact(map_coefficients(G, f, parent = GT), t-b)

    i = 0
    local N
    while true
      if !iszero(constant_coefficient(g))
        N = norm(g)
        if is_squarefree(N)
          break
        end
      end
      i += 1
      g = evaluate(g, t-b)
      if i > 10
        error("not plausible")
      end
    end

    fN = factor(N)
    lf = [x for (x, _) in fN if degree(x) > degree(G)]
      #the gcd of x with deg(x) == deg(G) will yield a linear
      #factor, hence does not contribute further
    if length(lf) == 0
      return G
    end
  end
end


@doc raw"""
    swinnerton_dyer(V::Vector, x::Generic.Poly{<:Generic.RationalFunctionFieldElem})
    swinnerton_dyer(n::Int, x::Generic.Poly{<:Generic.RationalFunctionFieldElem})

Compute the minimal polynomial of $\sum \pm \sqrt{-(t+v_i)}$ evaluated at $x$.
$t$ is the generator of the base field of the parent of $x$.

In the second variant, the polynomial has roots $\sum\pm\sqrt{-(t+i)}$ for
  $i=1,\ldots,n$.
"""
function Hecke.swinnerton_dyer(V::Vector, x::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  n = length(V)
  @assert characteristic(parent(x)) == 0 || characteristic(parent(x)) > length(V)
  S = base_ring(x)
  T = gen(S)
  X = gen(parent(x))
  l0 = [(X^2 + T + i) for i = V]
  nps = 2^n
  l = [ vcat([2*one(S)], polynomial_to_power_sums(x, nps)) for x = l0]
  while n > 1
    i = 1
    while 2*i <= n
      l[i] = [sum(binomial(ZZRingElem(h), ZZRingElem(j))*l[2*i-1][j+1]*l[2*i][h-j+1] for j=0:h) for h=0:length(l[1])-1]
      i += 1
    end
    if isodd(n)
      l[i] = l[n]
      n = i
    else
      n = i-1
    end
  end
  f = power_sums_to_polynomial(l[1][2:end], parent(x))
  if x == gen(parent(x))
    return f
  else
    return f(x)
  end
end

function Hecke.swinnerton_dyer(n::Int, x::Generic.Poly{<:Generic.RationalFunctionFieldElem})
  return swinnerton_dyer(collect(1:n), x)
end

end
