underlying_lattice(O::AssociativeAlgebraOrder) = O.lattice

underlying_module(O::AssociativeAlgebraOrder) = underlying_module(underlying_lattice(O))

function underlying_module(O::AssociativeAlgebraOrder, R::Ring)
  @req R === base_ring(O) "The order has a different coefficient ring"
  return underlying_module(O)
end
algebra(O::AssociativeAlgebraOrder) = O.algebra
base_ring(O::AssociativeAlgebraOrder) = base_ring(underlying_lattice(O))
algebra_type(::Type{AssociativeAlgebraOrder{R, K, A}}) where {R, K, A} = A
base_ring_type(::Type{AssociativeAlgebraOrder{R, K, A}}) where {R, K, A} = R
function order_type(::Type{AssociativeAlgebraLattice{S, A}}) where {S, A <: AbstractAssociativeAlgebra}
  R = Hecke._lattice_coefficient_ring_type(S)
  return AssociativeAlgebraOrder{R, _ring_type(R), A}
end

_lattice_type(::Type{AssociativeAlgebraOrder{R, K, A}}) where {R, K, A} = AssociativeAlgebraLattice{R, A}

function defines_order(L::AssociativeAlgebraLattice{S, V})::Bool where {S, V <: AbstractAssociativeAlgebra}
  is_full_lattice(L) || return false
  L = coefficient_lattice(L)
  A = algebra(L)
  has_one(A) || return false
  one(A) in L || return false
  # TODO: Adapt the basis-product checks from AlgAssAbsOrd/Order.jl to
  # avoid constructing the entire product lattice.
  return issubset(L*L, L)
end

order(L::AssociativeAlgebraLattice; check::Bool = true) = AssociativeAlgebraOrder(coefficient_lattice(L); check)

function order(A::AbstractAssociativeAlgebra, R::Ring,
               data::Union{MatElem, EmbeddedModule, Vector};
               check::Bool = true, kwargs...)
  return order(lattice(A, R, data; kwargs...); check)
end

@doc raw"""
    any_order(A::AbstractAssociativeAlgebra, R::Ring)

Return an `AssociativeAlgebraOrder` in the unital algebra `A` over the
coefficient ring `R`. Support PIDs and maximal Dedekind orders whose
fraction field is the base field of `A`.
"""
function any_order(A::AbstractAssociativeAlgebra, R::Ring)
  @req has_one(A) "The ambient algebra must have an identity"
  L = lattice(A, R, basis(A))
  # The group basis already spans an order.
  (iszero(dim(A)) || A isa Hecke.GroupAlgebra) && return order(L; check = false)
  M = underlying_module(L)
  table = Hecke.multiplication_table(A; copy = false)
  scaled_module = EmbeddedModules._denominator_ideal_multiple(M, table)
  # If d is the denominator ideal, d*(L*L) is contained in L.
  # Thus (d*L)^2 is contained in d*L and adjoining 1 gives an order.
  N = underlying_module(lattice(A, R, [one(A)]))
  return order(A, R, scaled_module + N; check = false)
end

@doc raw"""
    preimage(f::AbsAlgAssMor, O::AssociativeAlgebraOrder)

Return the order `{x in domain(f) | f(x) in O}` over `base_ring(O)`.
Require `f` to be an injective, unital, matrix-backed algebra morphism over
a common scalar field, with `codomain(f) === algebra(O)`.
Support PID and maximal Dedekind coefficient rings.
"""
function preimage(f::AbsAlgAssMor, O::AssociativeAlgebraOrder)
  @req codomain(f) === algebra(O) "The order has a different ambient algebra"
  M = _preimage(f, underlying_module(O))
  # Injectivity and the full rank of O give a full lattice. Unitality and
  # multiplicativity give the identity and closure under multiplication,
  # so the order constructor need not check these properties again.
  return order(domain(f), base_ring(O), M; check = false)
end

@doc raw"""
    center(S::AssociativeAlgebraOrder)

Return `(Z, iota)`, where `Z` is the center order of `S` over `base_ring(S)`
and `iota` is the order inclusion `Z -> S`. The ambient algebra of `Z` is
the center of `algebra(S)`. Repeated calls return the same order and map.
Support PID and maximal Dedekind coefficient rings.
"""
function center(S::AssociativeAlgebraOrder{R, T, A}) where {R, T, A}
  C = StructureConstantAlgebra{elem_type(base_ring_type(A))}
  ZType = AssociativeAlgebraOrder{R, T, C}
  return get_attribute!(S, :center) do
    _, ZtoA = center(algebra(S))
    Z = preimage(ZtoA, S)
    q = _hom_from_ambient_matrix(underlying_module(Z),
                                 underlying_module(S), ZtoA.mat)
    return Z, _hom(Z, _OrderToOrderMapData(q, S); check = false)
  end::Tuple{ZType, AssociativeAlgebraOrderMap{ZType, typeof(S)}}
end

rank(O::AssociativeAlgebraOrder) = rank(underlying_lattice(O))
ambient_rank(O::AssociativeAlgebraOrder) = ambient_rank(underlying_lattice(O))
is_full_lattice(O::AssociativeAlgebraOrder) = is_full_lattice(underlying_lattice(O))
is_full_rank(O::AssociativeAlgebraOrder) = is_full_lattice(O)
degree(O::AssociativeAlgebraOrder) = dim(algebra(O))
iszero(O::AssociativeAlgebraOrder) = iszero(underlying_lattice(O))
characteristic(O::AssociativeAlgebraOrder) = characteristic(base_ring(algebra(O)))
is_commutative(O::AssociativeAlgebraOrder) = is_commutative(algebra(O))

function basis_matrix(O::AssociativeAlgebraOrder; copy::Bool = true)
  return basis_matrix(underlying_lattice(O); copy)
end

basis_pmatrix(O::AssociativeAlgebraOrder; copy::Bool = true) =
  basis_pmatrix(underlying_lattice(O); copy)

function basis_matrix_inverse(O::AssociativeAlgebraOrder; copy::Bool = true)
  B = basis_matrix_inverse(underlying_module(O))
  return copy ? deepcopy(B) : B
end

@attr Vector{elem_type(O)} function _basis(O::AssociativeAlgebraOrder)
  return [O(b; check = false) for b in basis(underlying_lattice(O); copy = false)]
end

function basis(O::AssociativeAlgebraOrder; copy::Bool = true)
  B = _basis(O)
  return copy ? Base.copy(B) : B
end

basis_alg(O::AssociativeAlgebraOrder; copy::Bool = true) = basis(underlying_lattice(O); copy)

function basis(O::AssociativeAlgebraOrder, A::AbstractAssociativeAlgebra; copy::Bool = true)
  @req A === algebra(O) "The algebras do not agree"
  return basis_alg(O; copy)
end

pseudo_basis(O::AssociativeAlgebraOrder; copy::Bool = true) = pseudo_basis(underlying_lattice(O); copy)

function in(x::Union{AbstractAssociativeAlgebraElem, PseudoElement, AssociativeAlgebraLatticeElem},
            O::AssociativeAlgebraOrder)
  return x in underlying_lattice(O)
end

is_compatible(O::AssociativeAlgebraOrder, P::AssociativeAlgebraOrder) =
  is_compatible(underlying_lattice(O), underlying_lattice(P))

issubset(O::AssociativeAlgebraOrder, P::AssociativeAlgebraOrder) =
  issubset(underlying_lattice(O), underlying_lattice(P))

module_index(O::AssociativeAlgebraOrder, P::AssociativeAlgebraOrder; check = true) =
  module_index(underlying_lattice(O), underlying_lattice(P); check)

==(O::AssociativeAlgebraOrder, P::AssociativeAlgebraOrder) =
  underlying_lattice(O) == underlying_lattice(P)

hash(O::AssociativeAlgebraOrder, h::UInt) = hash(underlying_lattice(O), h)

function intersect(O::AssociativeAlgebraOrder, P::AssociativeAlgebraOrder)
  return order(intersect(underlying_lattice(O), underlying_lattice(P)); check = false)
end

function show(io::IO, O::AssociativeAlgebraOrder)
  print(io, "Order over ")
  show(io, base_ring(O))
  print(io, " in ")
  show(io, algebra(O))
end
