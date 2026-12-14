# The coefficients are 1 modulo their own ideal and 0 modulo the others.
function _function_field_crt_coefficients(ideals::Vector{<:GenOrdIdl})
  S = order(first(ideals))
  length(ideals) == 1 && return [one(S)]
  products = _compute_products_for_make_coprime(ideals)
  return [last(idempotents(I, J)) for (I, J) in zip(ideals, products)]
end

function _local_residue_unit_group(P::GenOrdIdl, e::Int, Pe::GenOrdIdl)
  S = order(P)
  k, mk = residue_field(S, P)
  T, mT = unit_group(k)
  e == 1 && return T, mT, mk

  Q, mQ = quo(S, Pe)
  p = characteristic(k)
  q = order(k)
  tame_power = q
  while tame_power < e
    tame_power *= q
  end
  # The q-power acts as the identity on k and kills the principal units
  # once the exponent reaches e.
  tame = mQ(preimage(mk, mT(T[1])))^tame_power
  orders = ZZRingElem[q - 1]
  generators = [tame]
  pi = mQ(uniformizer(P))
  bs = [mQ(preimage(mk, b)) for b in absolute_basis(k)]
  starts = zeros(Int, e - 1)
  for i in 1:(e - 1)
    iszero(mod(i, p)) && continue
    starts[i] = length(generators) + 1
    n = p
    while i*n < e
      n *= p
    end
    pi_i = pi^i
    for b in bs
      push!(generators, one(Q) + b*pi_i)
      push!(orders, n)
    end
  end
  D = abelian_group(orders)

  function local_lift(c)
    return prod(i -> generators[i]^c[i], eachindex(generators); init = one(Q))
  end

  function local_log(a)
    coords = zeros(ZZRingElem, length(generators))
    coords[1] = preimage(mT, mk(lift(a)))[1]
    u = divexact(a, tame^coords[1])
    pi_depth = one(Q)
    for depth in 1:(e - 1)
      isone(u) && break
      pi_depth *= pi
      # In the filtration 1 + P^depth, (1 + b*pi^i)^(p^v) has
      # leading coefficient b^(p^v) at depth i*p^v. Undo Frobenius
      # before taking coordinates in the absolute basis of k.
      v, i = remove(ZZ(depth), p)
      step = p^v
      # The quotient is determined modulo P^(e - depth), so its
      # reduction to k is independent of the solution of divexact.
      leading = mk(lift(divexact(u - one(Q), pi_depth)))
      digits = absolute_coordinates(leading^(p^mod(-v, absolute_degree(k))))
      correction = one(Q)
      for j in eachindex(digits)
        index = starts[Int(i)] + j - 1
        digit = lift(ZZ, digits[j])*step
        coords[index] += digit
        correction *= generators[index]^digit
      end
      u = divexact(u, correction)
    end
    @assert isone(u)
    return D(coords)
  end

  return D, MapFromFunc(D, Q, local_lift, local_log), mQ
end

function _residue_unit_group(g::GenOrdIdl, factors)
  S = order(g)
  R, mR = quo(S, g)
  powers = [P^e for (P, e) in factors]
  local_data = [_local_residue_unit_group(P, e, Pe)
                for ((P, e), Pe) in zip(factors, powers)]
  groups = FinGenAbGroup[d[1] for d in local_data]
  B, projections, injections = biproduct(groups)
  crt = _function_field_crt_coefficients(powers)

  function residue_lift(c)
    a = zero(S)
    for (i, (_, mD, mQ)) in enumerate(local_data)
      a += crt[i]*preimage(mQ, mD(projections[i](c)))
    end
    return mR(a)
  end

  function residue_log(a)
    @req parent(a) === R "Element belongs to a different residue ring"
    s = lift(a)
    c = zero(B)
    for (i, (_, mD, mQ)) in enumerate(local_data)
      c += injections[i](preimage(mD, mQ(s)))
    end
    return c
  end

  return B, MapFromFunc(B, R, residue_lift, residue_log)
end

# Pick an element of J^-1 of minimum valuation at every prime in the modulus.
# A basis of its numerator spans modulo P*N, so some basis element survives.
function _function_field_coprime_representative(J, primes, crt)
  S = order(J)
  Jinv = inv(J)
  N = numerator(Jinv; copy = false)
  bs = basis(N; copy = false)
  b = zero(S)
  for (P, coeff) in zip(primes, crt)
    PN = P*N
    a = first(a for a in bs if !(a in PN))
    b += coeff*a
  end
  return divexact(b*J, denominator(Jinv; copy = false))
end

struct FunctionFieldRayClassGroupMap{I <: GenOrdIdl,
                                     C <: FunctionFieldClassGroupMap, M <: Map}
  modulus::I
  ordinary::C
  residue_units::M
  smith::FinGenAbGroupHom
  class_lifts::Vector{I}
  class_power_logs::Vector{FinGenAbGroupElem}
end

domain(m::FunctionFieldRayClassGroupMap) = domain(m.smith)

function _function_field_ray_ideal(m::FunctionFieldRayClassGroupMap, v)
  S = order(m.modulus)
  A = ideal(S, one(S))
  for i in eachindex(v)
    e = v[i]
    iszero(e) && continue
    J = m.class_lifts[i]
    A *= isone(e) ? J : Base.power_by_squaring(J, BigInt(e))
  end
  return A
end

function (m::FunctionFieldRayClassGroupMap)(c::FinGenAbGroupElem)
  @req parent(c) === domain(m) "Element belongs to a different ray class group"
  x = m.smith(c)
  C = domain(m.ordinary)
  B = domain(m.residue_units)
  nC = ngens(C)
  v = Vector{ZZRingElem}(undef, nC)
  r = B(x[(nC + 1):(nC + ngens(B))])
  for i in 1:nC
    q, v[i] = Base.divrem(x[i], C.snf[i], RoundDown)
    r += q*m.class_power_logs[i]
  end
  b = lift(m.residue_units(r))
  return b*_function_field_ray_ideal(m, v)
end

function preimage(m::FunctionFieldRayClassGroupMap, I::GenOrdIdl)
  g = m.modulus
  S = order(g)
  @req order(I) === S "Ideal belongs to a different order"
  @req !iszero(I) "Ideal must be nonzero"
  @req isone(I + g) "Ideal must be coprime to the modulus"

  v = preimage(m.ordinary, I)[:]
  A = _function_field_ray_ideal(m, v)
  ok, a = is_principal_with_data(I*inv(A))
  @assert ok
  # d*a is integral and has the same local residue as a at the modulus.
  d = isone(A) ? one(S) : first(idempotents(A, g))
  R = codomain(m.residue_units)
  r = preimage(m.residue_units, R(S(data(d)*a)))
  return preimage(m.smith, codomain(m.smith)(vcat(v, r[:])))
end

@doc raw"""
    ray_class_group(g::GenOrdIdl)

Return the ray class group and its map for a nonzero integral ideal `g` of a
finite maximal order `S` in a finite separable extension of $k(x)$ with $k$ finite.
The group is the quotient of the fractional ideals coprime to `g` by the
principal ideals generated by elements $a$ with $v_P(a - 1) \ge e$ for
every prime power $P^e$ exactly dividing `g`.

The map `m` sends a class to a coprime integral ideal of `S`. Use
`preimage(m, I)` to compute the class of a nonzero integral ideal of the
same order coprime to `g`. For the unit modulus, return `class_group(S)`.
"""
function ray_class_group(
  g::GenOrdIdl{<:Generic.AbsSimpleFunctionField{<:FinFieldElem},
               <:PolyRing{<:FinFieldElem}}
)
  @req !iszero(g) "Modulus must be nonzero"
  S = order(g)
  C, mC = class_group(S)
  isone(g) && return C, mC

  factors = collect(factor(g))
  B, mB = _residue_unit_group(g, factors)
  R = codomain(mB)
  U, mU = unit_group(S)

  A = typeof(g)[mC(c) for c in gens(C)]
  replace = findall(J -> !isone(J + g), A)
  if !isempty(replace)
    primes = first.(factors)
    crt = _function_field_crt_coefficients(primes)
    for i in replace
      A[i] = _function_field_coprime_representative(A[i], primes, crt)
    end
  end

  # Use the same presentation as in NumFieldOrd/NfOrd/RayClassGrp.jl.
  # A residue unit b represents (b), so A_i^n_i = (a_i) gives the row
  # (n_i*e_i, -log_B(a_i)). Global units give relations in the kernel.
  nC = ngens(C)
  nB = ngens(B)
  relB = rels(B)
  nR = nrows(relB)
  rel = zero_matrix(ZZ, nC + nR + ngens(U), nC + nB)
  residue_columns = (nC + 1):(nC + nB)
  rel[(nC + 1):(nC + nR), residue_columns] = relB
  class_power_logs = FinGenAbGroupElem[]
  for i in 1:nC
    n = C.snf[i]
    ok, a = is_principal_with_data(Base.power_by_squaring(A[i], BigInt(n)))
    @assert ok
    r = preimage(mB, R(a))
    push!(class_power_logs, r)
    rel[i, i] = n
    for j in 1:nB
      rel[i, nC + j] = -r[j]
    end
  end
  for i in 1:ngens(U)
    r = preimage(mB, R(mU(U[i])))
    for j in 1:nB
      rel[nC + nR + i, nC + j] = r[j]
    end
  end

  G, smith = snf(abelian_group(rel))
  return G, FunctionFieldRayClassGroupMap(g, mC, mB, smith, A, class_power_logs)
end
