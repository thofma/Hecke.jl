base_ring(I::AssociativeAlgebraOrderIdeal) = base_ring(underlying_lattice(I))
underlying_lattice(I::AssociativeAlgebraOrderIdeal) = I.lattice
coefficient_lattice(I::AssociativeAlgebraOrderIdeal) =
  coefficient_lattice(underlying_lattice(I))
underlying_module(I::AssociativeAlgebraOrderIdeal) =
  underlying_module(underlying_lattice(I))

function underlying_module(I::AssociativeAlgebraOrderIdeal, R::Ring)
  @req R === base_ring(base_ring(I)) "The ideal has a different coefficient ring"
  return underlying_module(I)
end
algebra(I::AssociativeAlgebraOrderIdeal) = algebra(base_ring(I))

base_ring_type(::Type{AssociativeAlgebraOrderIdeal{O, L}}) where {O, L} = O
algebra_type(::Type{AssociativeAlgebraOrderIdeal{O, L}}) where {O, L} =
  algebra_type(O)
ideal_type(::Type{O}) where {O <: AssociativeAlgebraOrder} =
  AssociativeAlgebraOrderIdeal{O, algebra_type(O)}
ideal_type(O::AssociativeAlgebraOrder) = ideal_type(typeof(O))

function _check_ideal_side(side::Symbol)
  @req side in (:left, :right, :twosided) "Invalid ideal side"
  return nothing
end

is_left_ideal(I::AssociativeAlgebraOrderIdeal) =
  is_left_ideal(underlying_lattice(I))
is_right_ideal(I::AssociativeAlgebraOrderIdeal) =
  is_right_ideal(underlying_lattice(I))

@doc raw"""
    ideal(O::AssociativeAlgebraOrder, L::AssociativeAlgebraLattice;
          side, check = true)

Return the integral ideal represented by `L`, with `side` equal to `:left`,
`:right` or `:twosided`. The lattice must be contained in `O`, including when
`check = false`; that keyword only skips sidedness verification. The lattice
is shared with the ideal and must not be modified independently.
"""
function ideal(O::AssociativeAlgebraOrder, L::AssociativeAlgebraLattice;
               side::Symbol, check::Bool = true)
  return AssociativeAlgebraOrderIdeal(O, L; side, check)
end

function _ideal_generator(O::AssociativeAlgebraOrder,
                          x::AbstractAssociativeAlgebraElem)
  @req x in O "The generator is not contained in the order"
  return x
end

function _ideal_generator(O::AssociativeAlgebraOrder,
                          x::AssociativeAlgebraOrderElem)
  return _ideal_generator(O, elem_in_algebra(x; copy = false))
end

function _ideal_generator(O::AssociativeAlgebraOrder,
                          x::Union{IntegerUnion, RingElem})
  return elem_in_algebra(O(x); copy = false)
end

function _ideal_from_generators(O::AssociativeAlgebraOrder, generators;
                                side::Symbol, check::Bool = true)
  _check_ideal_side(side)
  A = algebra(O)
  v = elem_type(A)[_ideal_generator(O, x) for x in generators]
  N = lattice(A, base_ring(O), v)
  Lo = underlying_lattice(O)
  L = if side === :left
    Lo*N
  elseif side === :right
    N*Lo
  else
    Lo*N*Lo
  end
  return ideal(O, L; side, check)
end

@doc raw"""
    ideal(O::AssociativeAlgebraOrder, generators::AbstractVector;
          side, check = true)
    ideal(O::AssociativeAlgebraOrder, x; side, check = true)

Generate an integral left, right or two-sided ideal of `O`. Every generator
must belong to `O`, including when `check = false`. Generators may be order
elements, ambient algebra elements, or scalars coercible into `O`.
"""
ideal(O::AssociativeAlgebraOrder, generators::AbstractVector; kw...) =
  _ideal_from_generators(O, generators; kw...)

# Resolve AbstractAlgebra's typed-vector ideal constructor.
ideal(O::AssociativeAlgebraOrder,
      generators::AbstractVector{<:NCRingElement}; kw...) =
  _ideal_from_generators(O, generators; kw...)

function ideal(O::AssociativeAlgebraOrder,
               x::Union{AbstractAssociativeAlgebraElem,
                        AssociativeAlgebraOrderElem, IntegerUnion, RingElem};
               side::Symbol, check::Bool = true)
  return ideal(O, [x]; side, check)
end

left_ideal(O::AssociativeAlgebraOrder, x...; kw...) =
  ideal(O, x...; side = :left, kw...)
right_ideal(O::AssociativeAlgebraOrder, x...; kw...) =
  ideal(O, x...; side = :right, kw...)
twosided_ideal(O::AssociativeAlgebraOrder, x...; kw...) =
  ideal(O, x...; side = :twosided, kw...)

*(O::AssociativeAlgebraOrder,
  x::Union{AbstractAssociativeAlgebraElem, AssociativeAlgebraOrderElem,
           IntegerUnion, RingElem}) = left_ideal(O, x)
*(x::Union{AbstractAssociativeAlgebraElem, AssociativeAlgebraOrderElem,
           IntegerUnion, RingElem},
  O::AssociativeAlgebraOrder) = right_ideal(O, x)

in(x::AbstractAssociativeAlgebraElem, I::AssociativeAlgebraOrderIdeal) =
  x in coefficient_lattice(I)
in(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal) =
  elem_in_algebra(x; copy = false) in coefficient_lattice(I)

rank(I::AssociativeAlgebraOrderIdeal) = rank(coefficient_lattice(I))
ambient_rank(I::AssociativeAlgebraOrderIdeal) =
  ambient_rank(coefficient_lattice(I))
is_full_lattice(I::AssociativeAlgebraOrderIdeal) =
  is_full_lattice(coefficient_lattice(I))
is_full_rank(I::AssociativeAlgebraOrderIdeal) = is_full_lattice(I)
@attr Bool function iszero(I::AssociativeAlgebraOrderIdeal)
  return iszero(coefficient_lattice(I))
end

@attr Bool function isone(I::AssociativeAlgebraOrderIdeal)
  return coefficient_lattice(I) == underlying_lattice(base_ring(I))
end

basis(I::AssociativeAlgebraOrderIdeal; copy::Bool = true) =
  basis(coefficient_lattice(I); copy)
pseudo_basis(I::AssociativeAlgebraOrderIdeal; copy::Bool = true) =
  pseudo_basis(coefficient_lattice(I); copy)
basis_matrix(I::AssociativeAlgebraOrderIdeal; copy::Bool = true) =
  basis_matrix(coefficient_lattice(I); copy)

basis_pmatrix(I::AssociativeAlgebraOrderIdeal; copy::Bool = true) =
  basis_pmatrix(coefficient_lattice(I); copy)

is_compatible(I::AssociativeAlgebraOrderIdeal,
              J::AssociativeAlgebraOrderIdeal) = base_ring(I) === base_ring(J)

function _check_ideal_parents(I::AssociativeAlgebraOrderIdeal,
                              J::AssociativeAlgebraOrderIdeal)
  @req is_compatible(I, J) "The ideals have different base orders"
  return nothing
end

function ==(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal)
  return is_compatible(I, J) && underlying_module(I) == underlying_module(J)
end

function hash(I::AssociativeAlgebraOrderIdeal, h::UInt)
  return hash(underlying_module(I), hash(objectid(base_ring(I)), h))
end

function issubset(I::AssociativeAlgebraOrderIdeal,
                  J::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, J)
  return issubset(coefficient_lattice(I), coefficient_lattice(J))
end

function module_index(I::AssociativeAlgebraOrderIdeal,
                      J::AssociativeAlgebraOrderIdeal; check::Bool = true)
  _check_ideal_parents(I, J)
  return module_index(coefficient_lattice(I), coefficient_lattice(J); check)
end

@doc raw"""
    is_subset_locally(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal, p)

Return whether `I` localized at `p` is contained in `J` localized at `p`.
Require ideals of the same order.
"""
function is_subset_locally(I::AssociativeAlgebraOrderIdeal,
                            J::AssociativeAlgebraOrderIdeal, p)
  _check_ideal_parents(I, J)
  return is_subset_locally(underlying_module(I), underlying_module(J), p)
end

@doc raw"""
    is_equal_locally(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal, p)

Return whether ideals `I` and `J` of the same order have equal localizations
at `p`.
"""
function is_equal_locally(I::AssociativeAlgebraOrderIdeal,
                           J::AssociativeAlgebraOrderIdeal, p)
  _check_ideal_parents(I, J)
  return is_equal_locally(underlying_module(I), underlying_module(J), p)
end

@doc raw"""
    lattice_with_local_conditions(I::AssociativeAlgebraOrderIdeal, primes, ideals)

Return the integral ideal with localization `ideals[i]` at `primes[i]` and
the same localizations as `I` elsewhere. Require ideals of the same order
with the same fraction-field span and distinct primes. The resulting lattice
must be a left or right ideal; a common side of all inputs guarantees this.
"""
function lattice_with_local_conditions(I::AssociativeAlgebraOrderIdeal,
                                        primes, ideals::AbstractVector)
  for J in ideals
    _check_ideal_parents(I, J)
  end
  L = lattice_with_local_conditions(coefficient_lattice(I), primes,
                                    coefficient_lattice.(ideals))
  left = is_left_ideal(I) && all(is_left_ideal, ideals)
  right = is_right_ideal(I) && all(is_right_ideal, ideals)
  return _ideal_result(base_ring(I), L, left, right)
end

function _ideal_result(O::AssociativeAlgebraOrder,
                       L::AssociativeAlgebraLattice, left::Bool, right::Bool)
  if !left && !right
    Lo = underlying_lattice(O)
    left = issubset(Lo*L, L)
    right = issubset(L*Lo, L)
    @req left || right "The result is neither a left nor a right ideal"
  end
  side = left ? (right ? :twosided : :left) : :right
  return ideal(O, L; side, check = false)
end

function _ideal_result(I::AssociativeAlgebraOrderIdeal,
                       J::AssociativeAlgebraOrderIdeal,
                       L::AssociativeAlgebraLattice)
  left = is_left_ideal(I) &&
         is_left_ideal(J)
  right = is_right_ideal(I) &&
          is_right_ideal(J)
  return _ideal_result(base_ring(I), L, left, right)
end

function _ideal_result(I::AssociativeAlgebraOrderIdeal,
                       L::AssociativeAlgebraLattice)
  return _ideal_result(base_ring(I), L,
                       is_left_ideal(I),
                       is_right_ideal(I))
end

function +(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, J)
  return _ideal_result(I, J, coefficient_lattice(I) + coefficient_lattice(J))
end

function intersect(I::AssociativeAlgebraOrderIdeal,
                   J::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, J)
  return _ideal_result(I, J, intersect(coefficient_lattice(I),
                                      coefficient_lattice(J)))
end

zero(I::AssociativeAlgebraOrderIdeal) =
  twosided_ideal(base_ring(I), zero_lattice(algebra(I),
                                          base_ring(base_ring(I)));
                 check = false)
one(I::AssociativeAlgebraOrderIdeal) =
  twosided_ideal(base_ring(I), underlying_lattice(base_ring(I));
                 check = false)
copy(I::AssociativeAlgebraOrderIdeal) = _ideal_result(I, coefficient_lattice(I))

function *(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, J)
  L = coefficient_lattice(I)*coefficient_lattice(J)
  return _ideal_result(base_ring(I), L,
                       is_left_ideal(I),
                       is_right_ideal(J))
end

function ^(I::AssociativeAlgebraOrderIdeal, n::IntegerUnion)
  @req n >= 0 "The exponent must be nonnegative"
  return Base.power_by_squaring(I, n isa Integer ? n : BigInt(n))
end

Base.literal_pow(::typeof(^), I::AssociativeAlgebraOrderIdeal,
                 ::Val{n}) where {n} = I^n

function *(r::Union{IntegerUnion, RingElem}, I::AssociativeAlgebraOrderIdeal)
  R = base_ring(base_ring(I))
  if !(r isa IntegerUnion)
    @req parent(r) === R "The scalar must belong to the coefficient ring"
  end
  return _ideal_result(I, R(r)*coefficient_lattice(I))
end

*(I::AssociativeAlgebraOrderIdeal, r::Union{IntegerUnion, RingElem}) = r*I

function *(I::AssociativeAlgebraOrderIdeal,
           x::Union{AssociativeAlgebraOrderElem,
                    AbstractAssociativeAlgebraElem})
  a = _ideal_generator(base_ring(I), x)
  return _ideal_result(base_ring(I), coefficient_lattice(I)*a,
                       is_left_ideal(I), false)
end

function *(x::Union{AssociativeAlgebraOrderElem,
                    AbstractAssociativeAlgebraElem},
           I::AssociativeAlgebraOrderIdeal)
  a = _ideal_generator(base_ring(I), x)
  return _ideal_result(base_ring(I), a*coefficient_lattice(I),
                       false, is_right_ideal(I))
end

left_order(I::AssociativeAlgebraOrderIdeal) =
  left_order(coefficient_lattice(I))
right_order(I::AssociativeAlgebraOrderIdeal) =
  right_order(coefficient_lattice(I))

@doc raw"""
    is_invertible(I::AssociativeAlgebraOrderIdeal)

Return `(flag, J)`, testing invertibility of the stored order lattice.
The acting order must be the multiplier order on every declared side, and
`J` must satisfy both inverse product identities. The second return value is
a possibly fractional lattice, with the opposite action. On failure it is
not guaranteed to be an inverse.
"""
is_invertible(I::AssociativeAlgebraOrderIdeal) =
  is_invertible(underlying_lattice(I))

@doc raw"""
    inv(I::AssociativeAlgebraOrderIdeal)

Return the inverse of `I` as a possibly fractional order lattice, with the
opposite action. Require `I` to be invertible. The result satisfies the
inverse identities relative to the left and right multiplier orders.
"""
inv(I::AssociativeAlgebraOrderIdeal) = inv(underlying_lattice(I))

divexact_left(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal;
              check::Bool = true) =
  divexact_left(coefficient_lattice(I), coefficient_lattice(J); check)

divexact_right(I::AssociativeAlgebraOrderIdeal, J::AssociativeAlgebraOrderIdeal;
               check::Bool = true) =
  divexact_right(coefficient_lattice(I), coefficient_lattice(J); check)

function _ideal_lattice_product(O::AssociativeAlgebraOrder,
                                L::AssociativeAlgebraLattice,
                                M::AssociativeAlgebraLattice)
  N = coefficient_lattice(L)*coefficient_lattice(M)
  left = base_ring(L) === O && L.side in (:left, :twosided)
  right = base_ring(M) === O && M.side in (:right, :twosided)
  if !left && !right
    return N
  end
  side = left ? (right ? :twosided : :left) : :right
  return lattice(algebra(O), O, N; side, check = false)
end

# Mixed products can be fractional, so they return lattices. Retain actions
# of the ideal's distinguished order that follow from the outside factors.
*(I::AssociativeAlgebraOrderIdeal, L::AssociativeAlgebraLattice) =
  _ideal_lattice_product(base_ring(I), underlying_lattice(I), L)
*(L::AssociativeAlgebraLattice, I::AssociativeAlgebraOrderIdeal) =
  _ideal_lattice_product(base_ring(I), L, underlying_lattice(I))

function module_index(I::AssociativeAlgebraOrderIdeal,
                      O::AssociativeAlgebraOrder; check::Bool = true)
  @req base_ring(I) === O "The ideal has a different base order"
  return module_index(coefficient_lattice(I), underlying_lattice(O); check)
end

@doc raw"""
    norm(I::AssociativeAlgebraOrderIdeal)

Return the ordinary norm of `I` relative to its base order `O = base_ring(I)`.
Over a PID, return a normalized generator of the index ideal in the fraction
field. Over a maximal Dedekind domain, return a fractional coefficient ideal.
A rank-deficient ideal has norm zero; the ideal of a zero-dimensional order
has norm one. No invertibility or maximality of `O` is required.
"""
function norm(I::AssociativeAlgebraOrderIdeal)
  return Hecke.EmbeddedModules._ideal_norm(underlying_module(I),
                                          underlying_module(base_ring(I)))
end

@doc raw"""
    normred(I::AssociativeAlgebraOrderIdeal)

Return the reduced norm as an integral ideal of the coefficient ring.
Require the ambient algebra to be central simple over the coefficient
fraction field and the base order to be maximal. A smaller-rank ideal
has reduced norm zero. For a general separable algebra use
`normred_over_center(I)`.
"""
function normred(I::AssociativeAlgebraOrderIdeal)
  O, A = base_ring(I), algebra(I)
  @req dim(first(center(A))) == 1 && is_maximal(O) "The order must be maximal in a central simple algebra"
  R = base_ring(O)
  is_full_lattice(I) || return ideal(R, zero(R))
  n = isqrt(dim(A))
  # Over a complete DVR a full one-sided ideal of a maximal order is
  # principal (Reiner, Maximal Orders, local structure of maximal orders).
  # The determinant of multiplication by its generator is nrd(x)^n.
  return root(module_index(I, O), n)
end

@doc raw"""
    normred_over_center(I::AssociativeAlgebraOrderIdeal)

Return the reduced norm ideal in the center of the base order of `I`.
Require a full ideal of a maximal order in a separable algebra. The
ideal records the reduced norm in each simple component over its center.
"""
function normred_over_center(I::AssociativeAlgebraOrderIdeal)
  O = base_ring(I)
  @req is_full_lattice(I) && is_maximal(O) "Require a full ideal of a maximal order"
  Z, iota = center(O)
  N = twosided_ideal(Z, underlying_lattice(Z); check = false)
  M = underlying_module(O)
  for (p, e) in factor(module_index(I, O))
    for P in prime_ideals_over(Z, p)
      PO = twosided_ideal(O, image(iota, coefficient_lattice(P)) * O;
                           check = false)
      is_coprime(I, PO) && continue
      # Isolate the part at P. The ramification degree is at most degree(Z),
      # and p^e kills the p-primary part of O/I.
      H = I + PO^(e*degree(Z))
      E = first(quo(Z, P, p))
      B = first(quo(O, PO, p))
      # O_P is free over Z_P of rank n^2. The local index over R
      # contributes the residue degree times n times the norm valuation.
      d = dim(E)
      n = isqrt(divexact(dim(B), d))
      @assert n^2*d == dim(B)
      v = EmbeddedModules._coefficient_valuation(M, module_index(H, O), p)
      N *= P^divexact(v, d*n)
    end
  end
  return N
end

RandomExtensions.maketype(I::AssociativeAlgebraOrderIdeal, _) =
  elem_type(algebra(I))

function RandomExtensions.make(I::AssociativeAlgebraOrderIdeal, B::Int)
  @req B >= 0 "The coefficient bound must be nonnegative"
  return RandomExtensions.Make(I, make(ZZ, -B:B))
end

function RandomExtensions.make(I::AssociativeAlgebraOrderIdeal, args...)
  return RandomExtensions.Make(I, make(base_ring(base_ring(I)), args...))
end

function rand(rng::AbstractRNG,
              sp::SamplerTrivial{<:Make2{<:NCRingElem,
                                        <:AssociativeAlgebraOrderIdeal}})
  I, coefficients = sp[][1:end]
  R = base_ring(base_ring(I))
  c = elem_type(R)[R(rand(rng, coefficients)) for _ in 1:rank(I)]
  return elem_in_algebra(coefficient_lattice(I)(c; check = false))
end

@doc raw"""
    rand([rng], I::AssociativeAlgebraOrderIdeal, B::Int)
    rand([rng], I::AssociativeAlgebraOrderIdeal, r::AbstractUnitRange, args...)

Return an ambient algebra element in `I`. An integer bound `B` samples integer
basis coefficients in `-B:B`. Other arguments specify a sampler for the
coefficient ring, as in `rand(rng, base_ring(base_ring(I)), args...)`.
"""
rand(I::AssociativeAlgebraOrderIdeal, B::Int) = rand(Random.default_rng(), I, B)
rand(rng::AbstractRNG, I::AssociativeAlgebraOrderIdeal, B::Int) =
  rand(rng, make(I, B))
rand(I::AssociativeAlgebraOrderIdeal, r::AbstractUnitRange, args...) =
  rand(Random.default_rng(), I, r, args...)
rand(rng::AbstractRNG, I::AssociativeAlgebraOrderIdeal,
     r::AbstractUnitRange, args...) = rand(rng, make(I, r, args...))

@doc raw"""
    mod(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal)
    mod!(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal)

Return a representative in `base_ring(I)` of the additive coset `x + I`, using
normal-form reduction in the underlying lattice. Require
`parent(x) === base_ring(I)`. The ideal may have either sidedness or smaller
rank. The mutating form replaces `x`.
"""
function mod(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal)
  @req parent(x) === base_ring(I) "The element has a different parent order"
  y = mod(elem_in_lattice(x), coefficient_lattice(I))
  return AssociativeAlgebraOrderElem(parent(x), y)
end

function mod!(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal)
  x.elem_in_lattice = elem_in_lattice(mod(x, I))
  return x
end

@doc raw"""
    contract(I::AssociativeAlgebraOrderIdeal, R::Ring)
    intersect(I::AssociativeAlgebraOrderIdeal, R::Ring)

For `R === base_ring(base_ring(I))`, return the ideal of scalars `r` in `R`
whose images `r*1` belong to `I`, using the inverse image under the scalar
inclusion. For a compatible suborder `OO`, use `contract(I, OO)`.
"""
function contract(I::AssociativeAlgebraOrderIdeal, R::Ring)
  @req R === base_ring(base_ring(I)) "Not the coefficient ring of the order"
  iszero(base_ring(I)) && return ideal(R, one(R))
  O = base_ring(I)
  K = base_ring(algebra(O))
  S = embedded_module(R, K, identity_matrix(K, 1); is_basis_matrix = true)
  B = matrix(K, 1, degree(O), ambient_coordinates(one(O); copy = false))
  f = _hom_from_ambient_matrix(S, underlying_module(O), B)
  return ideal(R, preimage(f, underlying_module(I)))
end

intersect(I::AssociativeAlgebraOrderIdeal, R::Ring) = contract(I, R)
intersect(R::Ring, I::AssociativeAlgebraOrderIdeal) = contract(I, R)
minimum(I::AssociativeAlgebraOrderIdeal{<:AssociativeAlgebraOrder{ZZRing}}) =
  gen(contract(I, ZZ))

function is_coprime(I::AssociativeAlgebraOrderIdeal,
                    J::AssociativeAlgebraOrderIdeal)
  _check_ideal_parents(I, J)
  return coefficient_lattice(I) + coefficient_lattice(J) ==
         underlying_lattice(base_ring(I))
end

@doc raw"""
    idempotents(I::AssociativeAlgebraOrderIdeal,
                J::AssociativeAlgebraOrderIdeal)

Require `I + J` to be the base order `O`. Return order elements `a` in `I` and
`b` in `J` such that `a + b == one(O)`. When both ideals are two-sided, these
give complementary idempotents modulo their intersection.
"""
function idempotents(I::AssociativeAlgebraOrderIdeal,
                     J::AssociativeAlgebraOrderIdeal)
  @req is_coprime(I, J) "The ideals are not coprime"
  O = base_ring(I)
  f, pI, _ = addition_map(underlying_module(I), underlying_module(J),
                         underlying_module(O))
  z = preimage(f, elem_in_module(one(O)))
  a = AssociativeAlgebraLatticeElem(coefficient_lattice(I), pI(z))
  x = O(a; check = false)
  return x, one(O) - x
end

@doc raw"""
    extend(I::AssociativeAlgebraOrderIdeal, OO::AssociativeAlgebraOrder;
           side = :twosided)

Require `base_ring(I)` to be contained in the compatible order `OO`. Return
`OO*I`, `I*OO`, or `OO*I*OO` according to `side`.
"""
function extend(I::AssociativeAlgebraOrderIdeal,
                OO::AssociativeAlgebraOrder; side::Symbol = :twosided)
  _check_ideal_side(side)
  @req issubset(base_ring(I), OO) "The base order is not contained in OO"
  L = coefficient_lattice(I)
  Lo = underlying_lattice(OO)
  side !== :right && (L = Lo*L)
  side !== :left && (L = L*Lo)
  return ideal(OO, L; side, check = false)
end

*(OO::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal) =
  extend(I, OO; side = :left)
*(I::AssociativeAlgebraOrderIdeal, OO::AssociativeAlgebraOrder) =
  extend(I, OO; side = :right)

@doc raw"""
    contract(I::AssociativeAlgebraOrderIdeal, OO::AssociativeAlgebraOrder)

Require `OO` to be contained in the compatible order `base_ring(I)`. Return
the inverse image of `I` under the inclusion of `OO`, with base order `OO`.
This is `I` intersected with `OO`; known left and right sidedness is retained.
"""
function contract(I::AssociativeAlgebraOrderIdeal,
                  OO::AssociativeAlgebraOrder)
  O = base_ring(I)
  if get_attribute(OO, :maximal_order, nothing) === O
    M = underlying_module(I)
    if issubset(M, underlying_module(OO))
      # The inclusion OO ⊆ O preserves the known ideal action on M.
      left, right = is_left_ideal(I), is_right_ideal(I)
      side = left ? (right ? :twosided : :left) : :right
      return AssociativeAlgebraOrderIdeal(OO, M;
                                          side, check = false)
    end
  else
    @req issubset(OO, O) "OO is not contained in the base order"
  end
  f = underlying_map(inclusion_map(underlying_lattice(OO),
                                  underlying_lattice(O)))
  M = preimage(f, underlying_module(I))
  L = lattice(algebra(OO), base_ring(OO), M)
  return _ideal_result(OO, L,
                       is_left_ideal(I),
                       is_right_ideal(I))
end

intersect(I::AssociativeAlgebraOrderIdeal, OO::AssociativeAlgebraOrder) =
  contract(I, OO)
intersect(OO::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal) =
  contract(I, OO)

@doc raw"""
    invmod(x::AssociativeAlgebraOrderElem, I::AssociativeAlgebraOrderIdeal)

Return a reduced representative of the inverse of `x` modulo `I`. Require
`parent(x) === base_ring(I)` and `I` to be two-sided. Both inverse identities
must hold modulo `I`; `x` need not be a unit of its parent order.
Throw an error if no inverse exists.
"""
function invmod(x::AssociativeAlgebraOrderElem,
                I::AssociativeAlgebraOrderIdeal)
  flag, y = _inverse_mod(x, I; check_exists = false)
  @req flag "Not invertible modulo I"
  return y
end

function _inverse_mod(x::AssociativeAlgebraOrderElem,
                      I::AssociativeAlgebraOrderIdeal; check_exists::Bool)
  O = parent(x)
  @req O === base_ring(I) "The element has a different parent order"
  @req is_left_ideal(I) && is_right_ideal(I) "The ideal must be two-sided"
  L = underlying_lattice(O)
  f = underlying_map(multiplication_map(L, elem_in_lattice(x); side = :left))
  g = underlying_map(inclusion_map(coefficient_lattice(I), L))
  h, p, _ = addition_map(f, g)
  u = one(O)
  v = elem_in_module(u)
  if check_exists && !(ambient_coordinates(v; copy = false) in image(h))
    return false, zero(O)
  end
  z = preimage(h, v)
  y = AssociativeAlgebraOrderElem(O, AssociativeAlgebraLatticeElem(L, p(z)))
  if x*y - u in I && y*x - u in I
    return true, mod(y, I)
  end
  return false, zero(O)
end

@doc raw"""
    powermod(x::AssociativeAlgebraOrderElem, n::IntegerUnion,
             I::AssociativeAlgebraOrderIdeal)

Return a representative of `x^n` modulo the two-sided ideal `I`. Require
`parent(x) === base_ring(I)`. Negative exponents use `invmod(x, I)` and do
not require an inverse in the order itself.
"""
function powermod(x::AssociativeAlgebraOrderElem, n::IntegerUnion,
                  I::AssociativeAlgebraOrderIdeal)
  O = parent(x)
  @req O === base_ring(I) "The element has a different parent order"
  @req is_left_ideal(I) && is_right_ideal(I) "The ideal must be two-sided"
  if n < 0
    return powermod(invmod(x, I), n isa Integer ? -widen(n) : -n, I)
  end
  y = mod(one(O), I)
  a = mod(x, I)
  while !iszero(n)
    isodd(n) && (y = mod(y*a, I))
    n = div(n, 2)
    !iszero(n) && (a = mod(a*a, I))
  end
  return y
end

function show(io::IO, I::AssociativeAlgebraOrderIdeal)
  print(io, "Integral ideal of ")
  show(io, base_ring(I))
end

@doc raw"""
    pradical(O::AssociativeAlgebraOrder, p)

Return the inverse image in `O` of the Jacobson radical of `O/(p*O)`, as an
integral two-sided ideal of `O`. Use a nonzero coefficient prime ideal `p`,
or a prime element over a PID.
Require the residue algebra to be supported by `radical`.
"""
function pradical(O::AssociativeAlgebraOrder, p)
  B, f = quo(O, p)
  # radical on a zero algebra over a finite field currently fails in
  # regular_matrix_algebra, which requires a nonempty generator list.
  iszero(dim(B)) && return kernel(f)
  return preimage(f, radical(B))::ideal_type(O)
end

@doc raw"""
    prime_ideals_over(O::AssociativeAlgebraOrder, p)

Return all maximal two-sided ideals of `O` containing `p*O`. Use a nonzero
coefficient prime ideal `p`, or a prime element over a PID. Require support
for the residue-algebra radical and semisimple decomposition. Return an
empty vector for a zero-dimensional order.
"""
function prime_ideals_over(O::AssociativeAlgebraOrder, p)
  return _prime_ideals_over(O, pradical(O, p), p)
end

function _prime_ideals_over(O::AssociativeAlgebraOrder,
                            J::AssociativeAlgebraOrderIdeal, p;
                            strict_containment::Bool = false)
  # J is the p-radical. As in Friedrichs, Berechnung von Maximalordnungen
  # ueber Dedekindringen, Algorithm 5.23, use the simple factors of O/J.
  B, f = quo(O, J, p)
  primes = ideal_type(O)[]
  iszero(dim(B)) && return primes
  B.issemisimple = 1
  components = decompose(B)
  if length(components) == 1
    !strict_containment && push!(primes, J)
    return primes
  end
  for (C, iota) in components
    # The complement of a primitive central idempotent generates the
    # kernel of projection onto its simple component.
    e = one(B) - iota(one(C))
    push!(primes, preimage(f, ideal(B, [e]; side = :twosided)))
  end
  return primes
end

function _maximal_matrix_ideal_containing(D, J, side)
  K, n = base_ring(D), Hecke._matdeg(D)
  b = basis(J; copy = false)
  T = zero_matrix(K, n*length(b), n)
  for (i, x) in enumerate(b)
    M = matrix(x)
    T[(i - 1)*n + 1:i*n, :] = side === :left ? M : transpose(M)
  end
  # Left ideals consist of matrices with rows in a fixed subspace. Take
  # any hyperplane containing that subspace. Transpose for right ideals.
  v = Hecke.kernel(T; side = :right)[:, 1]
  j = findfirst(x -> !iszero(x), v)
  E = identity_matrix(K, n)
  for i in 1:n
    E[i, j] -= v[i]/v[j]
  end
  return ideal(D, side === :left ? E : transpose(E); side)
end

function _maximal_ideals_over_factor(O, P, p, side;
                                     all::Bool = false, containing = nothing)
  B, f = quo(O, P, p)
  J = containing === nothing ? nothing : image(f, containing)
  J !== nothing && dim(J) == dim(B) && return ideal_type(O)[]
  is_commutative(B) && return [P]

  @req base_ring(B) isa Hecke.FinField "Noncommutative residue factors require a finite field"
  C, CtoB = Hecke._as_algebra_over_center(B)
  D, CtoD = Hecke._as_matrix_algebra(C)
  ideals = if J !== nothing
    b = elem_type(D)[CtoD(preimage(CtoB, x)) for x in basis(J; copy = false)]
    JD = Hecke._ideal_from_kgens(D, b; side)
    [_maximal_matrix_ideal_containing(D, JD, side)]
  elseif all
    Hecke.maximal_ideals(D; side)
  else
    [Hecke.maximal_ideal(D; side)]
  end

  # The matrix ideals are over the center of B. Expand their bases over
  # the residue field before lifting through the projection.
  Z, ZtoB = center(B)
  z = ZtoB.(basis(Z))
  result = ideal_type(O)[]
  for H in ideals
    b = elem_type(B)[c*CtoB(preimage(CtoD, x))
                     for x in basis(H; copy = false) for c in z]
    S = Hecke._ideal_from_kgens(B, b; side)
    M = preimage(f.data, S)
    L = lattice(algebra(O), base_ring(O), M)
    push!(result, ideal(O, L; side, check = false))
  end
  return result
end

@doc raw"""
    maximal_integral_ideals(O::AssociativeAlgebraOrder, p; side)

Return all maximal left or right ideals of `O` containing `p*O`.
Use `side = :left` or `:right`. Noncommutative simple residue factors
must be over finite fields.
"""
function maximal_integral_ideals(O::AssociativeAlgebraOrder, p; side::Symbol)
  @req side in (:left, :right) "The side must be :left or :right"
  result = ideal_type(O)[]
  for P in prime_ideals_over(O, p)
    append!(result, _maximal_ideals_over_factor(O, P, p, side; all = true))
  end
  return result
end

@doc raw"""
    maximal_integral_ideal(O::AssociativeAlgebraOrder, p; side)

Return one maximal left or right ideal of `O` containing `p*O`.
Use the hypotheses of `maximal_integral_ideals`.
"""
function maximal_integral_ideal(O::AssociativeAlgebraOrder, p; side::Symbol)
  @req side in (:left, :right) "The side must be :left or :right"
  primes = prime_ideals_over(O, p)
  @req !isempty(primes) "The order has no prime ideals above the given prime"
  return only(_maximal_ideals_over_factor(O, first(primes), p, side))
end

maximal_integral_ideal(O::AssociativeAlgebraOrder, p, side::Symbol) =
  maximal_integral_ideal(O, p; side)

@doc raw"""
    maximal_integral_ideal_containing(I::AssociativeAlgebraOrderIdeal, p, side)

Return a maximal left or right ideal of the base order of `I` containing
`I` and `p*O`. Require `I` to be an ideal on the specified side and such
a maximal ideal to exist. Use the residue hypotheses of
`maximal_integral_ideals`.
"""
function maximal_integral_ideal_containing(I::AssociativeAlgebraOrderIdeal,
                                           p, side::Symbol)
  @req side in (:left, :right) "The side must be :left or :right"
  @req (side === :left ? is_left_ideal(I) : is_right_ideal(I)) "The ideal has the wrong sidedness"
  O = base_ring(I)
  for P in prime_ideals_over(O, p)
    result = _maximal_ideals_over_factor(O, P, p, side; containing = I)
    isempty(result) || return only(result)
  end
  throw(ArgumentError("No maximal ideal above the given prime contains the ideal"))
end

@doc raw"""
    primary_decomposition(I::AssociativeAlgebraOrderIdeal, O = base_ring(I))

Return pairs `(Q, P)`, with `Q` a `P`-primary ideal of `O`, whose product
is `I`. Require a full integral ideal of `O` and a commutative separable
ambient algebra. The order need not be maximal.
"""
function primary_decomposition(I::AssociativeAlgebraOrderIdeal,
                               O::AssociativeAlgebraOrder = base_ring(I))
  A = algebra(O)
  @req is_commutative(A) && is_separable(A) "The ambient algebra must be commutative and separable"
  @req is_full_lattice(I) "The ideal must have full rank"
  if base_ring(I) !== O
    I = twosided_ideal(O, coefficient_lattice(I))
  end
  result = Tuple{ideal_type(O), ideal_type(O)}[]
  for (p, e) in _primary_moduli(I)
    append!(result, _primary_components_at(I, p, e))
  end
  return result
end

function _primary_moduli(I::AssociativeAlgebraOrderIdeal)
  O = base_ring(I)
  return factor(contract(I, base_ring(O)))
end

function _primary_components_at(I::AssociativeAlgebraOrderIdeal, p, e)
  O = base_ring(I)
  result = Tuple{ideal_type(O), ideal_type(O)}[]
  for P in prime_ideals_over(O, p)
    is_coprime(I, P) && continue
    # In the local factor at P, the radical of O/pO has nilpotency
    # index at most degree(O), and p^e annihilates O/I there.
    Q = I + P^(degree(O)*e)
    push!(result, (Q, P))
  end
  return result
end

@doc raw"""
    factor(I::AssociativeAlgebraOrderIdeal)

Return the prime ideal factorization of `I` as a dictionary. Require a
full ideal of a maximal order in a commutative separable algebra.
"""
function factor(I::AssociativeAlgebraOrderIdeal)
  O = base_ring(I)
  @req is_commutative(O) && is_maximal(O) "The base order must be commutative and maximal"
  @req is_full_lattice(I) "The ideal must have full rank"
  M = underlying_module(O)
  result = Dict{ideal_type(O), Int}()
  for (p, e) in _primary_moduli(I), (Q, P) in _primary_components_at(I, p, e)
    B, _ = quo(O, P, p)
    v = EmbeddedModules._coefficient_valuation(M, module_index(Q, O), p)
    # Each successive layer P^j/P^(j+1) has dimension one over O/P.
    result[P] = divexact(v, dim(B))
  end
  return result
end
