################################################################################
#
#  Embedded module interface
#
################################################################################

function _map_to_ambient(x::AbstractAssociativeAlgebraElem, M::EmbeddedModule)
  @assert parent(x) === M.overstructure
  t = _tmp_mat_overring(M, 1)
  elem_to_mat_row!(t, 1, x)
  return t
end

function _map_to_ambient(x::Vector{<:AbstractAssociativeAlgebraElem}, M::EmbeddedModule)
  return coordinates!(_tmp_mat_overring(M, length(x)), x)
end

function pseudo_basis(M::EmbeddedModule{_PID}, A::Union{AbstractAssociativeAlgebra, ModAlgAss})
  return [_pseudo_element(x, ring(M)) for x in basis(M, A)]
end

function pseudo_basis(M::EmbeddedModule{_DD}, A::AbstractAssociativeAlgebra)
  pm = basis_pmatrix(M)
  pmmat = matrix(pm)
  pmc = coefficient_ideals(pm)
  res = PseudoElement{elem_type(A), fractional_ideal_type(ring(M))}[]
  for i in 1:nrows(pmmat)
    push!(res, _pseudo_element(elem_from_mat_row(A, pmmat, i), pmc[i]))
  end
  return res
end

function basis(M::EmbeddedModule, A::AbstractAssociativeAlgebra)
  bmat = basis_matrix(M)
  res = elem_type(A)[]
  for i in 1:nrows(bmat)
    push!(res, elem_from_mat_row(A, bmat, i))
  end
  return res
end

################################################################################
#
#  Coordinates
#
################################################################################

function coordinates(A::AbstractAssociativeAlgebra, v::Vector{<:AbstractAssociativeAlgebraElem{T}}) where {T}
  n = length(v)
  M = zero_matrix(base_ring(A), n, dim(A))
  return coordinates!(M, v)
end

function coordinates!(M::MatrixElem{T}, A::Vector{<:AbstractAssociativeAlgebraElem{T}}) where T
  n = length(A)
  @assert nrows(M) == n
  d = ncols(M)
  K = base_ring(M)

  for i = 1:n
    elem_to_mat_row!(M, i, A[i])
    #for j = 1:d
    #  M[i, j] = deepcopy(coeff(A[i], j))
    #end
  end
  return M
end

coordinates(A::Vector{<:AbstractAssociativeAlgebraElem}) = basis_matrix(A)

function coordinates(A::Vector{<:PseudoElement}, R::Ring)
  return coordinates(A, R, _ring_type(R))
end

function coordinates(A::Vector{<:PseudoElement}, R::Ring, ::Type{_PID})
  return coordinates(element.(A))
end

function coordinates(A::Vector{<:PseudoElement}, R::Ring, ::Type{_DD})
  M = coordinates(element.(A))
  coeff = fractional_ideal.(A)
  return pseudo_matrix(R, M, coeff)
end

################################################################################
#
#  Accessors and construction
#
################################################################################

_lattice_coefficient_ring(R::Ring) = R
_lattice_coefficient_ring(O::NCRing) = base_ring(O)
_lattice_coefficient_ring_type(::Type{R}) where {R <: Ring} = R
_lattice_coefficient_ring_type(::Type{O}) where {O <: NCRing} = base_ring_type(O)
_lattice_field(A::AbstractAssociativeAlgebra) = base_ring(A)
_lattice_field(V::ModAlgAss) = coefficient_ring(V)
_lattice_field_type(::Type{A}) where {A <: AbstractAssociativeAlgebra} = base_ring_type(A)
_lattice_field_type(::Type{<:ModAlgAss{K}}) where {K} = K
_lattice_ambient_type(::Type{AssociativeAlgebraLattice{S, V}}) where {S, V} = V

_underlying_module_type(::Type{AssociativeAlgebraLattice{S, V}}) where {S, V} =
  _embedded_module_type(_lattice_coefficient_ring_type(S), _lattice_field_type(V))

underlying_module(L::AssociativeAlgebraLattice) = L.M::_underlying_module_type(typeof(L))
ambient_space(L::AssociativeAlgebraLattice) = L.ambient
algebra(L::AssociativeAlgebraLattice{S, V}) where {S, V <: AbstractAssociativeAlgebra} = ambient_space(L)
algebra(L::AssociativeAlgebraLattice{S, V}) where {S, V <: ModAlgAss} = algebra(ambient_space(L))
base_ring(L::AssociativeAlgebraLattice) = L.base_ring
coefficient_ring(L::AssociativeAlgebraLattice) = ring(underlying_module(L))
base_field(L::AssociativeAlgebraLattice) = overring(underlying_module(L))
base_ring_type(::Type{AssociativeAlgebraLattice{S, V}}) where {S, V} = S
algebra_type(::Type{AssociativeAlgebraLattice{S, V}}) where {S, V <: AbstractAssociativeAlgebra} = V
algebra_type(::Type{AssociativeAlgebraLattice{S, V}}) where {S, K, T, A, V <: ModAlgAss{K, T, A}} = A

@doc raw"""
    coefficient_lattice(L::AssociativeAlgebraLattice)

Forget the order action on `L`, retaining its ambient object and coefficient
module. The result shares the embedded module with `L`; its defining data must
not be mutated independently. Return `L` itself for a coefficient lattice.
"""
function coefficient_lattice(L::AssociativeAlgebraLattice{S, V}) where {S, V}
  S <: Ring && return L
  return get_attribute!(L, :coefficient_lattice) do
    AssociativeAlgebraLattice(ambient_space(L), coefficient_ring(L),
                              underlying_module(L))
  end::AssociativeAlgebraLattice{_lattice_coefficient_ring_type(S), V}
end

function _lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring,
                  M::EmbeddedModule)
  return AssociativeAlgebraLattice(A, R, M)
end

lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring,
        M::EmbeddedModule) = _lattice(A, R, M)

function _lattice_like(L::AssociativeAlgebraLattice, M::EmbeddedModule;
                       side::Symbol = L.side)
  return AssociativeAlgebraLattice(ambient_space(L), base_ring(L), M;
                                    side, check = false)
end

function lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring, M::MatElem; is_basis_matrix::Bool = false)
  @req base_ring(M) === _lattice_field(A) "The matrix and algebra have different base rings"
  @req ncols(M) == dim(A) "The matrix has the wrong number of columns"
  N = embedded_module(R, _lattice_field(A), M; overstructure = A,
                       is_basis_matrix)
  return _lattice(A, R, N)
end

function lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring, M::PMat; is_basis_matrix::Bool = false)
  @req _ring_type(R) === _DD "Pseudo-matrices are only supported over Dedekind domains"
  @req base_ring(M) === R "The pseudo-matrix and lattice have different base rings"
  @req base_ring(matrix(M)) === _lattice_field(A) "The pseudo-matrix and algebra have different scalar rings"
  @req ncols(M) == dim(A) "The pseudo-matrix has the wrong number of columns"
  N = embedded_module(R, _lattice_field(A), M; overstructure = A, is_basis_matrix)
  return _lattice(A, R, N)
end

function lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring,
                  elts::Vector{<:Union{AbstractAssociativeAlgebraElem, ModAlgAssElem}})
  @req all(x -> parent(x) === A, elts) "The elements must belong to the ambient algebra"
  M = coordinates(A, elts)
  return lattice(A, R, M)
end

function lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring, elts::Vector{<:PseudoElement})
  @req all(x -> parent(element(x)) === A, elts) "The elements must belong to the ambient algebra"
  @req _ring_type(R) === _DD "Pseudo-elements are only supported over Dedekind domains"
  return lattice(A, R, coordinates(elts, R))
end

function zero_lattice(A::Union{AbstractAssociativeAlgebra, ModAlgAss}, R::Ring)
  return lattice(A, R, zero_matrix(_lattice_field(A), 0, dim(A)))
end

################################################################################
#
#  Basis and rank
#
################################################################################

function basis_matrix(L::AssociativeAlgebraLattice; copy::Bool = true)
  M = basis_matrix(underlying_module(L))
  return copy ? deepcopy(M) : M
end

function basis_pmatrix(L::AssociativeAlgebraLattice; copy::Bool = true)
  P = basis_pmatrix(underlying_module(L))
  return copy ? deepcopy(P) : P
end

function pseudo_basis(L::AssociativeAlgebraLattice; copy::Bool = true)
  B = pseudo_basis(underlying_module(L), ambient_space(L))
  return copy ? deepcopy(B) : B
end

@doc raw"""
    basis(L::AssociativeAlgebraLattice; copy::Bool = true)

For PID coefficients, return a basis of `L` as ambient elements.
The basis is cached; return a shallow copy of the vector if `copy` is `true`.
"""
function basis(L::AssociativeAlgebraLattice; copy::Bool = true)
  @req _ring_type(coefficient_ring(L)) === _PID "Use pseudo_basis for lattices over Dedekind domains"
  if !isdefined(L, :basis)
    L.basis = basis(underlying_module(L), ambient_space(L))
  end
  B = L.basis::Vector{elem_type(ambient_space(L))}
  return copy ? Base.copy(B) : B
end

rank(L::AssociativeAlgebraLattice) = rank(underlying_module(L))

ambient_rank(L::AssociativeAlgebraLattice) = ambient_rank(underlying_module(L))

is_full_lattice(L::AssociativeAlgebraLattice) = has_full_rank(underlying_module(L))

is_full_rank(L::AssociativeAlgebraLattice) = is_full_lattice(L)

iszero(L::AssociativeAlgebraLattice) = iszero(rank(L))

function is_compatible(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  ambient_space(L) === ambient_space(M) || return false
  return base_ring(L) === base_ring(M) && L.side === M.side
end

function _check_compatible(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  @req is_compatible(L, M) "The lattices have different ambient modules"
  return nothing
end

################################################################################
#
#  Containment and equality
#
################################################################################

function in(x::Union{AbstractAssociativeAlgebraElem, ModAlgAssElem}, L::AssociativeAlgebraLattice)
  @req parent(x) === ambient_space(L) "The element and lattice have different ambient algebras"
  return in(x, underlying_module(L))
end

function in(x::PseudoElement, L::AssociativeAlgebraLattice)
  @req parent(element(x)) === ambient_space(L) "The element and lattice have different ambient algebras"
  return in(x, underlying_module(L))
end

function in(x::AssociativeAlgebraLatticeElem, L::AssociativeAlgebraLattice)
  return elem_in_ambient(x) in L
end

function issubset(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  @req is_compatible(L, M) "The lattices have different ambient modules"
  return issubset(underlying_module(L), underlying_module(M))
end

@doc raw"""
    module_index(N::AssociativeAlgebraLattice, L::AssociativeAlgebraLattice; check = true)

Return the index ideal of `N` in `L` in `coefficient_ring(L)` for PID or
maximal Dedekind coefficients. Require compatible lattices with the same
rank; if `check` is `true`, also require `N` to be contained in `L`.
Over a PID, use `gen` to obtain a normalized generator of the index ideal.
"""
function module_index(N::AssociativeAlgebraLattice, L::AssociativeAlgebraLattice; check = true)
  check && _check_compatible(N, L)
  return module_index(underlying_module(N), underlying_module(L); check)
end

function ==(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  L === M && return true
  return is_compatible(L, M) && underlying_module(L) == underlying_module(M)
end

function Base.hash(L::AssociativeAlgebraLattice, h::UInt)
  return hash(underlying_module(L), hash(L.side, hash(objectid(base_ring(L)), h)))
end

################################################################################
#
#  Printing
#
################################################################################

function show(io::IO, L::AssociativeAlgebraLattice)
  print(io, "Lattice of rank ", rank(L), " in ")
  show(io, ambient_space(L))
end

function basis_matrix_inverse(L::AssociativeAlgebraLattice; copy::Bool = true)
  @req is_full_lattice(L) "The lattice must have full rank"
  @req _ring_type(coefficient_ring(L)) === _PID "A pseudo-basis has no integral inverse"
  B = basis_matrix_inverse(underlying_module(L))
  return copy ? deepcopy(B) : B
end

function _map_to_ambient(x::ModAlgAssElem, M::EmbeddedModule)
  @req parent(x) === overstructure(M) "The element has a different ambient module"
  return coordinates(x; copy = false)
end

function coordinates(V::ModAlgAss, v::Vector{<:ModAlgAssElem})
  @req all(x -> parent(x) === V, v) "The elements have different ambient modules"
  B = zero_matrix(coefficient_ring(V), length(v), dim(V))
  for i in eachindex(v)
    B[i, :] = coordinates(v[i]; copy = false)
  end
  return B
end

function basis(M::EmbeddedModule{_PID}, V::ModAlgAss)
  B = basis_matrix(M)
  return elem_type(V)[V(B[i, :]) for i in 1:nrows(B)]
end

function pseudo_basis(M::EmbeddedModule{_DD}, V::ModAlgAss)
  P = basis_pmatrix(M)
  B, I = matrix(P), coefficient_ideals(P)
  return [_pseudo_element(V(B[i, :]), I[i]) for i in 1:nrows(B)]
end

function lattice(V::ModAlgAss, R::Ring, elts::Vector{<:PseudoElement})
  @req _ring_type(R) === _DD "Pseudo-elements require Dedekind coefficients"
  B = coordinates(V, element.(elts))
  return lattice(V, R, pseudo_matrix(R, B, fractional_ideal.(elts)))
end

@doc raw"""
    lattice(V, O::NCRing, data; side = :right, check = true,
            generate = false, is_basis_matrix = false)

Construct a lattice over an associative algebra order `O` in its algebra or
an algebra module `V`. Matrices and pseudo-matrices specify the coefficient
module over `base_ring(O)`. By default verify its stability; `generate = true`
instead forms its order span. Algebra ambients support `:left`, `:right`, and
`:twosided`; module ambients have right action. `check = false` skips stability
verification, but still checks parents, coefficient rings, and dimensions.
"""
function lattice(V::Union{AbstractAssociativeAlgebra, ModAlgAss}, O::NCRing,
                 data; side::Symbol = :right, check::Bool = true,
                 generate::Bool = false, is_basis_matrix::Bool = false)
  @req O isa AssociativeAlgebraOrder "The acting ring must be an associative algebra order"
  R = base_ring(O)
  L = if data isa AssociativeAlgebraLattice
    @req ambient_space(data) === V "The lattice has a different ambient object"
    @req coefficient_ring(data) === R "The coefficient rings do not agree"
    @req base_ring(data) === R || base_ring(data) === O "The lattice has a different acting order"
    coefficient_lattice(data)
  elseif data isa EmbeddedModule
    lattice(V, R, data)
  elseif data isa Union{MatElem, PMat}
    B = data isa MatElem && base_ring(data) === R ? change_base_ring(_lattice_field(V), data) : data
    lattice(V, R, B; is_basis_matrix)
  else
    lattice(V, R, data)
  end
  @req side in (:left, :right, :twosided) "Invalid lattice action"
  @req !(V isa ModAlgAss) || side === :right "Modules have right action"
  @req (V isa ModAlgAss ? algebra(V) : V) === algebra(O) "Algebras do not agree"
  if data isa AssociativeAlgebraLattice && base_ring(data) === O &&
     data.side === side && !generate
    @req !check || _defines_lattice(data, side) "The lattice is not invariant under the order"
    return data
  end
  if generate
    L = _order_span(L, O, side)
  end
  return AssociativeAlgebraLattice(V, O, underlying_module(L);
                                    side, check = check && !generate)
end

function zero_lattice(V::Union{AbstractAssociativeAlgebra, ModAlgAss},
                      O::NCRing; side::Symbol = :right)
  return lattice(V, O, zero_lattice(V, base_ring(O)); side, check = false)
end
