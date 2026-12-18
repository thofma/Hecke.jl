for f in (:tr, :trred, :norm, :normred)
  @eval function $f(x::AssociativeAlgebraOrderElem)
    return base_ring(parent(x))($f(elem_in_algebra(x; copy = false)))
  end
end

for f in (:charpoly, :minpoly, :reduced_charpoly)
  @eval function $f(x::AssociativeAlgebraOrderElem)
    return change_base_ring(base_ring(parent(x)), $f(elem_in_algebra(x; copy = false)))
  end
  @eval function $f(R::PolyRing, x::AssociativeAlgebraOrderElem)
    return change_base_ring(base_ring(R), $f(elem_in_algebra(x; copy = false)); parent = R)
  end
end

function representation_matrix(x::AssociativeAlgebraOrderElem{<:AssociativeAlgebraOrder{R, _PID}},
                               side::Symbol = :left) where {R}
  @req side === :left || side === :right "The side must be :left or :right"
  O = parent(x)
  B = basis_matrix(O; copy = false)
  M = B*representation_matrix(elem_in_algebra(x; copy = false), side)*
      basis_matrix_inverse(O; copy = false)
  return change_base_ring(base_ring(O), M)
end

for (f, g) in ((:_trace_matrix, :tr), (:_trred_matrix, :trred))
  @eval @attr dense_matrix_type(R) function $f(O::AssociativeAlgebraOrder{R, _PID}) where {R}
    return _trace_matrix(O, $g, base_ring(O))
  end
end

function _trace_matrix(O::AssociativeAlgebraOrder, f, R)
  b = basis_alg(O; copy = false)
  N = zero_matrix(R, degree(O), degree(O))
  for i in eachindex(b), j in i:length(b)
    N[i, j] = R(f(b[i]*b[j]))
    N[j, i] = N[i, j]
  end
  return N
end

function trace_matrix(O::AssociativeAlgebraOrder; copy::Bool = true)
  M = _trace_matrix(O)
  return copy ? deepcopy(M) : M
end

function trred_matrix(O::AssociativeAlgebraOrder; copy::Bool = true)
  M = _trred_matrix(O)
  return copy ? deepcopy(M) : M
end

@doc raw"""
    discriminant(O::AssociativeAlgebraOrder)

Return the reduced-trace discriminant of `O`. Over a PID, return an element
of the coefficient ring; over a supported maximal Dedekind ring, return
an integral ideal of the coefficient ring. Reduced traces must be defined
for the ambient algebra. The zero-dimensional order has discriminant one.
"""
@attr EmbeddedModules._discriminant_type(typeof(underlying_module(O))) function discriminant(O::AssociativeAlgebraOrder)
  G = trace_matrix(algebra(O), trred)
  return EmbeddedModules.discriminant(underlying_module(O), G)
end

@doc raw"""
    trace_dual(O::AssociativeAlgebraOrder)

Return the two-sided order lattice of elements `x` such that
`trred(x*y)` is in the coefficient ring for every `y` in `O`.
Require a nondegenerate reduced-trace pairing. The result may be fractional.
"""
function trace_dual(O::AssociativeAlgebraOrder)
  A = algebra(O)
  G = trace_matrix(A, trred)
  @req !iszero(det(G)) "The reduced-trace pairing is degenerate"
  D = EmbeddedModules.dual(underlying_module(O))
  M = EmbeddedModules.linear_image(D, inv(G); overstructure = A)
  L = lattice(A, base_ring(O), M)
  # Cyclicity of the trace makes the dual stable under both actions.
  return lattice(A, O, L; side = :twosided, check = false)
end

@doc raw"""
    denominator_ideal(L::AssociativeAlgebraLattice, O::AssociativeAlgebraOrder)
    denominator_ideal(x::AbstractAssociativeAlgebraElem, O::AssociativeAlgebraOrder)

Return the ideal of coefficient scalars that multiply `L`, or `x`, into
`O`. Use the coefficient lattice of `L` and require the same coefficient
ring and ambient algebra as `O`.
"""
function denominator_ideal(L::AssociativeAlgebraLattice,
                           O::AssociativeAlgebraOrder)
  return EmbeddedModules._denominator_ideal(underlying_module(L),
                                            underlying_module(O))
end

function denominator_ideal(x::AbstractAssociativeAlgebraElem,
                           O::AssociativeAlgebraOrder)
  @req parent(x) === algebra(O) "The element has a different ambient algebra"
  return denominator_ideal(lattice(algebra(O), base_ring(O), [x]), O)
end

denominator_ideal(x::AssociativeAlgebraOrderElem, O::AssociativeAlgebraOrder) =
  denominator_ideal(elem_in_algebra(x; copy = false), O)

denominator_ideal(I::AssociativeAlgebraOrderIdeal, O::AssociativeAlgebraOrder) =
  denominator_ideal(coefficient_lattice(I), O)

function _infinite_radical_powers_type(A, K::Union{
    RationalFunctionField{T, U}, AbsSimpleFunctionField{T, U}}) where {T, U}
  R = Hecke.KInftyRing{T, U}
  if K isa RationalFunctionField
    P = elem_type(R)
  else
    R = order_type(typeof(K), R)
    P = ideal_type(R)
  end
  I = ideal_type(order_type(AssociativeAlgebraLattice{R, typeof(A)}))
  return Tuple{Int, Vector{P}, Vector{Vector{I}}}
end

# Assume K is k(x) or a finite separable extension of k(x), with k finite.
# The K-algebra A must be central simple and remain a division algebra
# over the completion K_v at every place v of K above infinity.
#
# Return (n, S, powers), where n is the degree of A and S lists the places
# above infinity. Let T be a maximal order over the ring of functions regular
# at S. For p = S[i], let J be the unique maximal two-sided ideal of T
# containing p*T. For 0 <= r < n,
#   powers[i][r + 1] = J^r = {a in T | v_p(normred(a)) >= r}.
@attr _infinite_radical_powers_type(A, base_ring(A)) function
_infinite_radical_powers(A::AbstractAssociativeAlgebra)
  K = base_ring(A)
  @req Hecke.is_central(A) "The algebra must be central"
  n = Hecke.degree_as_central_simple_algebra(A)
  if K isa RationalFunctionField
    R = Hecke.localization(K, degree)
    S = [gen(R)]
  else
    @req Hecke._is_separable(K) "The function field must be separable"
    R = Hecke.infinite_maximal_order(K)
    S = Hecke._infinite_places(K)
  end
  T = foldl(pmaximal_overorder, S; init = any_order(A, R))
  powers = map(S) do p
    J = pradical(T, p)
    V, _ = quotient_vector_space(underlying_module(T), underlying_module(J), p)
    # Let c be the matrix size in A_p = M_c(D), with D a division algebra.
    # Over the residue field, dim(T/J) = c*n, so dim(V) = n iff c = 1.
    # See Reiner, Maximal Orders, Sections 12-14 and 17.
    @req dim(V) == n "The algebra must be division at every infinite place"
    [J^r for r in 0:(n - 1)]
  end
  return n, S, powers
end

# Riemann-Roch needs both lattices in the same coordinates over k(x).
# Return a matrix whose rows form a k[x]-basis of the finite lattice or
# a basis of the infinite lattice over the valuation ring at infinity.
# For K = k(x), basis_matrix(M) already has this form.
_section_matrix(M::EmbeddedModule{_PID}) = basis_matrix(M)

# For each summand I*b of the pseudo-basis, take a*b for a in a basis of I.
# Expand each coordinate of a*b in the power basis of K over k(x).
@attr dense_matrix_type(Hecke.base_field(Hecke.overring(M))) function
_section_matrix(M::EmbeddedModule)
  F = Hecke.base_field(Hecke.overring(M))
  P = basis_pmatrix(M)
  B = matrix(P)
  rows = [reduce(vcat, coordinates.(a .* B[i, :]))
          for (i, I) in enumerate(Hecke.coefficient_ideals(P))
          for a in basis(I)]
  return matrix(F, rows)
end

# Let S list the places of K above infinity. For K = k(x) there is one
# such place. Otherwise S = Hecke._infinite_places(K).
# The integer vector m gives a lower bound at each place in S.
# At p = S[i], require v_p(normred(a)) >= m[i]. For example, m = [2, -1]
# requires the reduced norm to vanish to order at least 2 at S[1] and
# allows at most a simple pole at S[2].
#
# Return row bases for O and the lattice of elements of A satisfying these
# bounds. Riemann-Roch computes their intersection V(m).
function _section_matrices(O::AssociativeAlgebraOrder,
                           m::AbstractVector{<:IntegerUnion})
  R, K = base_ring(O), base_ring(algebra(O))
  @req((R isa PolyRing{<:FinFieldElem} && K isa RationalFunctionField) ||
       (R isa Hecke.FiniteFunctionFieldOrder && is_maximal(R)),
       "Expected the finite maximal order of a global function field")
  n, S, powers = _infinite_radical_powers(algebra(O))
  @req length(m) == length(S) "Expected one exponent per infinite place"
  # fldmod(e, n) returns (q, r) with q = floor(e/n) and e = q*n + r.
  # Thus 0 <= r < n even for negative e, so J^r is in the table.
  # In the division case J^n = p*T, hence J^e = p^q*J^r.
  exps = [fldmod(Int(e), n) for e in m]
  # Each J is the unit ideal away from its prime p.
  I = prod(P[r + 1] for (P, (_, r)) in zip(powers, exps))
  L = underlying_module(I)
  for (p, (q, _)) in zip(S, exps)
    if !iszero(q)
      L = EmbeddedModules._scale_coefficient_prime_power(L, p, q)
    end
  end
  return _section_matrix(underlying_module(O)), _section_matrix(L)
end

# Return the dimension of V(m) over the full constant field of K.
function _section_dimension(O::AssociativeAlgebraOrder,
                            m::AbstractVector{<:IntegerUnion})
  d = Hecke._riemann_roch_dim(_section_matrices(O, m)...)
  K = base_ring(algebra(O))
  return K isa RationalFunctionField ? d :
         divexact(d, Hecke.constant_field_degree(K))
end

# Compute [O^*:R^*]. Let S be the places of K above infinity and R the
# ring of functions regular outside S. Let k be the full constant field
# of K and Q = |k|. Assume O is an R-order in a central simple K-algebra
# of degree n that is division at every place in S.
#
# Write v_S(u) = (v_p(u))_{p in S} and L = {v_S(u) | u in R^*} in Z^S.
# Since normred(u*x) = u^n*normred(x) for u in R^*, we get a homomorphism
#   f: O^*/R^* -> L/nL,  [x] |-> v_S(normred(x)) + nL.
#
# For m = v_S(u) with u in R^*, consider the k-vector space
#   V(m) = {x in O | v_p(normred(x)) >= m_p for all p in S}.
# We claim that
#   m + nL lies in im(f) iff V(m) != 0.
#
# If m + nL lies in im(f), there are x in O^* and c in R^* with
# v_S(normred(x)) = m + n*v_S(c). Then c^(-1)*x is nonzero in V(m).
#
# Conversely, let x be nonzero in V(m). Then normred(x)/u is regular
# outside S since normred(x) lies in R, and at S by the bounds defining
# V(m). Since the algebra is division, this ratio is nonzero, hence in k^*.
# Thus v_S(normred(x)) = m and normred(x) is a unit of R. The reduced
# characteristic polynomial gives x^(-1) in O, so f([x]) = m + nL.
#
# Count h = |im(f)| by testing m = a*M, where the rows of M form a
# Z-basis of L and 0 <= a_i < n. For |S| = 1 we have L = 0.
# Since ker(v_S on R^*) = k^*, we have ker(f) = (V(0) - {0})/k^*.
# Thus [O^*:R^*] = h*(Q^d - 1)/(Q - 1) for d = dim_k V(0)
# (cf. Wei and Yu, Lemma 2.4 for one place).
function _unit_group_modulo_scalars_order(O::AssociativeAlgebraOrder)
  K = base_ring(algebra(O))
  n, S, _ = _infinite_radical_powers(algebra(O))
  d = _section_dimension(O, zeros(Int, length(S)))
  Q = K isa RationalFunctionField ? order_of(base_ring(K)) :
      order_of(Hecke.defining_constant_field(K))^Hecke.constant_field_degree(K)

  h = ZZ(1) # The zero class
  if length(S) > 1
    M = matrix(Hecke._unit_valuation_map(K))
    labels = Hecke.cartesian_product_iterator(0:n-1, length(S) - 1)
    for a in Iterators.drop(labels, 1)
      if !iszero(_section_dimension(O, a*M))
        h += 1
      end
    end
  end
  return divexact(Q^d - 1, Q - 1)*h
end
