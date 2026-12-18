const FiniteFunctionFieldOrder = GenOrd{
  <:Generic.AbsSimpleFunctionField{<:FinFieldElem}, <:PolyRing{<:FinFieldElem}
}

# For the set S of places above infinity, the localization sequence is
# 1 -> K^* -> O^* -> Z^S -> Pic(F) -> Cl(O) -> 0,
# where K is the exact constant field. The unit map to Z^S uses valuations
# positive at zeros. See Rosen, Number Theory in Function Fields, Chapter 7
# (S-units), and Hartshorne, Algebraic Geometry, Proposition II.6.5.
@attr Tuple{FinGenAbGroupHom, DivisorClassGroupMap} function
_infinite_place_class_map(F::Generic.AbsSimpleFunctionField{<:FinFieldElem})
  S = _infinite_places(F)
  G, mD = _divisor_class_group(F)
  V = free_abelian_group(length(S))
  phi = hom(V, G, [preimage(mD, divisor(P)) for P in S])
  return phi, mD
end

# The two maximal orders are the same subring of F, with possibly different
# bases. Rebuild the ideal using its basis as elements of the target order.
function _transport_finite_ideal(O::FiniteFunctionFieldOrder, I::GenOrdIdl)
  O === order(I) && return I
  return ideal(O, [O(data(b)) for b in basis(I; copy = false)])
end

struct FunctionFieldClassGroupMap{O <: FiniteFunctionFieldOrder,
                                  D <: DivisorClassGroupMap}
  order::O
  divisors::D
  projection::FinGenAbGroupHom
  smith::FinGenAbGroupHom
end

domain(m::FunctionFieldClassGroupMap) = domain(m.smith)

function (m::FunctionFieldClassGroupMap)(c::FinGenAbGroupElem)
  @req parent(c) === domain(m) "Element belongs to a different class group"
  D = m.divisors(preimage(m.projection, m.smith(c)))
  I, _ = ideals(D)
  # Clearing the denominator preserves the ideal class.
  return _transport_finite_ideal(m.order, numerator(I))
end

function preimage(
  m::FunctionFieldClassGroupMap, I::Union{GenOrdIdl, GenOrdFracIdl}
)
  @req order(I) === m.order "Ideal belongs to a different order"
  @req !is_zero(I) "Ideal must be nonzero"
  F = field(m.order)
  O = finite_maximal_order(F)
  D = if m.order === O
    divisor(I)
  elseif I isa GenOrdIdl
    divisor(_transport_finite_ideal(O, I))
  else
    J = _transport_finite_ideal(O, numerator(I; copy = false))
    divisor(fractional_ideal(J, denominator(I; copy = false)))
  end
  return preimage(m.smith, m.projection(preimage(m.divisors, D)))
end

@doc raw"""
    class_group(O::FiniteFunctionFieldOrder)

Return the ideal class group of the finite maximal order `O` of a finite
separable extension of $k(x)$ with $k$ finite. The map `m` sends a class to a
representative integral ideal of `O`. Use `preimage(m, I)` to compute the
class of a nonzero integral or fractional ideal of `O`.
"""
function class_group(O::FiniteFunctionFieldOrder)
  F = field(O)
  @req _is_separable(F) "Extension must be separable"
  @req is_maximal(O) "Order must be maximal"
  phi, mD = _infinite_place_class_map(F)
  Q, q = quo(codomain(phi), phi, false)
  C, sigma = snf(Q)
  return C, FunctionFieldClassGroupMap(O, mD, q, sigma)
end

@doc raw"""
    is_principal_with_data(I::GenOrdIdl)
    is_principal_with_data(I::GenOrdFracIdl)

Test whether `I` is principal in a finite maximal order `O` of a finite
separable extension of $k(x)$ with $k$ finite. Return `(true, a)` for a
generator `a` of `I`, including zero for the zero ideal. For an integral
ideal, `a` belongs to `O`. For a fractional ideal, `a` belongs to its
ambient field. Return `(false, 1)` with the same parent if `I` is
nonprincipal.
"""
function is_principal_with_data(
  I::GenOrdIdl{<:Generic.AbsSimpleFunctionField{<:FinFieldElem},
               <:PolyRing{<:FinFieldElem}}
)
  O = order(I)
  F = field(O)
  @req _is_separable(F) "Extension must be separable"
  @req is_maximal(O) "Order must be maximal"
  has_princ_gen(I) && return true, _princ_gen(I)
  I.is_principal == 2 && return false, one(O)

  a = if is_zero(I)
    zero(O)
  else
    Ocan = finite_maximal_order(F)
    D = divisor(_transport_finite_ideal(Ocan, I))
    phi, mD = _infinite_place_class_map(F)
    # Complete the finite divisor to a principal divisor using infinity places.
    ok, v = has_preimage_with_preimage(phi, -preimage(mD, D))
    if !ok
      I.is_principal = 2
      return false, one(O)
    end
    S = _infinite_places(F)
    E = _factor_base_divisor(F, divisor.(S), v[eachindex(S)])
    ok, f = is_principal_with_data(D + E)
    @assert ok
    O(f)
  end

  I.princ_gen = a
  I.is_principal = 1
  return true, a
end

function is_principal_with_data(
  I::GenOrdFracIdl{<:Generic.AbsSimpleFunctionField{<:FinFieldElem},
                   <:PolyRing{<:FinFieldElem}}
)
  ok, a = is_principal_with_data(numerator(I; copy = false))
  ok || return false, one(field(order(I)))
  return true, divexact(data(a), denominator(I; copy = false))
end

# Let S = (P_1, ..., P_s) = _infinite_places(F) and let R be the ring of
# functions in F regular outside S. Return an injection Z^(s-1) -> Z^s
# whose matrix has rows forming a Z-basis of
#   L = {(v_{P_1}(u), ..., v_{P_s}(u)) | u in R^*}.
# Indeed, u in F^* belongs to R^* iff div(u) is supported on S. Thus
#   L = ker(phi), where phi(m) = [sum_i m_i P_i] in Pic(F).
# This kernel need not be saturated since Pic(F) can have torsion.
function _unit_valuation_map(F::Generic.AbsSimpleFunctionField{<:FinFieldElem})
  phi, _ = _infinite_place_class_map(F)
  H, incl = kernel(phi, false)
  _, beta = snf(H)
  return compose(beta, incl)
end

@doc raw"""
    unit_group(O::FiniteFunctionFieldOrder) -> FinGenAbGroup, Map

Return the unit group of the finite maximal order `O` of a finite separable
extension of $k(x)$ with $k$ finite. The map `m` sends group elements to units
of `O`. Use `preimage(m, a)` to recover the coordinates of a unit `a`.
The first generator corresponds to the multiplicative group of the exact
constant field, followed by generators of the free part.
"""
function unit_group(O::FiniteFunctionFieldOrder)
  F = field(O)
  @req _is_separable(F) "Extension must be separable"
  @req is_maximal(O) "Order must be maximal"
  K, iK = constant_field(F)
  T, mT = unit_group(K)
  S = _infinite_places(F)
  constant_preimage(f) = preimage(mT, preimage(iK, f))
  if isone(length(S))
    function preimage_constant_unit(a::GenOrdElem)
      @req is_unit(a) "Element must be a unit"
      return constant_preimage(data(a))
    end
    return T, MapFromFunc(T, O, t -> O(iK(mT(t))), preimage_constant_unit)
  end

  valuation_map = _unit_valuation_map(F)
  B = domain(valuation_map)
  V = codomain(valuation_map)
  divisors = divisor.(S)
  witnesses = elem_type(F)[]
  for b in gens(B)
    v = valuation_map(b)
    D = _factor_base_divisor(F, divisors, v[eachindex(S)])
    ok, f = is_principal_with_data(D)
    @assert ok
    push!(witnesses, f)
  end

  function free_unit(b)
    f = one(F)
    for i in eachindex(witnesses)
      e = b[i]
      w = witnesses[i]
      # Function field powering requires a nonnegative exponent.
      f *= e < 0 ? inv(w)^(-e) : w^e
    end
    return f
  end

  U, (pT, pB), (jT, jB) = biproduct(T, B)
  image_unit(u) = O(iK(mT(pT(u))) * free_unit(pB(u)))

  function preimage_unit(a::GenOrdElem)
    @req is_unit(a) "Element must be a unit"
    f = data(a)
    A = f * order(first(S))
    v = V([valuation(A, P) for P in S])
    b = preimage(valuation_map, v)
    t = constant_preimage(divexact(f, free_unit(b)))
    return jT(t) + jB(b)
  end

  return U, MapFromFunc(U, O, image_unit, preimage_unit)
end
