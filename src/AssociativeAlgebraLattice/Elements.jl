elem_type(::Type{T}) where {T <: AssociativeAlgebraLattice} =
  AssociativeAlgebraLatticeElem{T, elem_type(_underlying_module_type(T)), elem_type(_lattice_ambient_type(T))}

parent_type(::Type{AssociativeAlgebraLatticeElem{S, T, U}}) where {S, T, U} = S

parent(x::AssociativeAlgebraLatticeElem) = x.parent

################################################################################
#
#  Construction
#
################################################################################

@doc raw"""
    (L::AssociativeAlgebraLattice)(a::Union{AbstractAssociativeAlgebraElem, ModAlgAssElem}; check::Bool = true)

Construct an element of `L` from an element of its ambient object. If `check`
is `true`, check that `a` belongs to `L`.
"""
function (L::AssociativeAlgebraLattice)(a::Union{AbstractAssociativeAlgebraElem, ModAlgAssElem}; check::Bool = true)
  @req parent(a) === ambient_space(L) "The element and lattice have different ambient algebras"
  b = copy(a)
  c = a isa ModAlgAssElem ? coordinates(b; copy = false) : coefficients(b; copy = false)
  m = _element_from_ambient_coordinates(underlying_module(L), c; check)
  return AssociativeAlgebraLatticeElem(L, m, b)
end

@doc raw"""
    (L::AssociativeAlgebraLattice)(v::Vector; check::Bool = true)

Construct an element of `L` from its basis coordinates. Over a PID, coordinates
lie in `coefficient_ring(L)`. Over a Dedekind domain, they lie in the fraction field
and, if `check` is `true`, must belong to the respective pseudo-basis coefficient
ideals. The length of `v` must equal `rank(L)`.
"""
function (L::AssociativeAlgebraLattice)(v::Vector; check::Bool = true)
  M = underlying_module(L)
  @req length(v) == rank(M) "The coordinates have the wrong length"
  C = _coordinate_ring(M)
  c = deepcopy(elem_type(C)[C(a) for a in v])
  return AssociativeAlgebraLatticeElem(L, _element_from_coordinates(M, c; check))
end

function (L::AssociativeAlgebraLattice)(m::EmbeddedModuleElem; check::Bool = true)
  @req parent(m) === underlying_module(L) "The element belongs to a different embedded module"
  n = _element_from_ambient_coordinates(underlying_module(L), ambient_coordinates(m); check)
  return AssociativeAlgebraLatticeElem(L, n)
end

function (L::AssociativeAlgebraLattice)(x::AssociativeAlgebraLatticeElem; check::Bool = true)
  return L(elem_in_ambient(x); check)
end

(L::AssociativeAlgebraLattice)() = zero(L)

zero(L::AssociativeAlgebraLattice) = L(zero(ambient_space(L)); check = false)

zero(x::AssociativeAlgebraLatticeElem) = zero(parent(x))

################################################################################
#
#  Representations
#
################################################################################

@doc raw"""
    elem_in_module(x::AssociativeAlgebraLatticeElem)

Return the stored element of the embedded module underlying the parent lattice
of `x`.
"""
function elem_in_module(x::AssociativeAlgebraLatticeElem)
  return x.elem_in_module
end

@doc raw"""
    elem_in_ambient(x::AssociativeAlgebraLatticeElem)

Return the stored element of the ambient object, computed on first use.
"""
function elem_in_ambient(x::AssociativeAlgebraLatticeElem)
  if !isdefined(x, :elem_in_ambient)
    x.elem_in_ambient = ambient_space(parent(x))(ambient_coordinates(elem_in_module(x)); copy = false)
  end
  return x.elem_in_ambient
end

@doc raw"""
    coordinates(x::AssociativeAlgebraLatticeElem; copy::Bool = true)

Return the coefficient-ring basis coordinates of `x` over a PID.
Throw an error for Dedekind coefficients; use `pseudo_coordinates` instead.
"""
coordinates(x::AssociativeAlgebraLatticeElem; copy::Bool = true) =
  coordinates(x.elem_in_module; copy)

pseudo_coordinates(x::AssociativeAlgebraLatticeElem; copy::Bool = true) =
  pseudo_coordinates(x.elem_in_module; copy)

ambient_coordinates(x::AssociativeAlgebraLatticeElem; copy::Bool = true) =
  ambient_coordinates(x.elem_in_module; copy)

################################################################################
#
#  Module arithmetic
#
################################################################################

function +(x::AssociativeAlgebraLatticeElem, y::AssociativeAlgebraLatticeElem)
  @req parent(x) === parent(y) "The elements have different parent lattices"
  return AssociativeAlgebraLatticeElem(parent(x),
                                      elem_in_module(x) + elem_in_module(y))
end

function -(x::AssociativeAlgebraLatticeElem, y::AssociativeAlgebraLatticeElem)
  @req parent(x) === parent(y) "The elements have different parent lattices"
  return AssociativeAlgebraLatticeElem(parent(x),
                                      elem_in_module(x) - elem_in_module(y))
end

-(x::AssociativeAlgebraLatticeElem) =
  AssociativeAlgebraLatticeElem(parent(x), -elem_in_module(x))

function *(a::IntegerUnion, x::AssociativeAlgebraLatticeElem)
  return _scale_lattice_element(coefficient_ring(parent(x))(a), x)
end

*(a::RingElem, x::AssociativeAlgebraLatticeElem) = _scale_lattice_element(a, x)

function _scale_lattice_element(a::RingElem, x::AssociativeAlgebraLatticeElem)
  L = parent(x)
  @req parent(a) === coefficient_ring(L) "The scalar does not belong to the coefficient ring"
  return AssociativeAlgebraLatticeElem(L, a*elem_in_module(x))
end

*(x::AssociativeAlgebraLatticeElem, a::Union{IntegerUnion, RingElem}) = a * x

iszero(x::AssociativeAlgebraLatticeElem) = iszero(elem_in_module(x))

################################################################################
#
#  Equality, copying and printing
#
################################################################################

function ==(x::AssociativeAlgebraLatticeElem, y::AssociativeAlgebraLatticeElem)
  return parent(x) === parent(y) && elem_in_module(x) == elem_in_module(y)
end

function Base.hash(x::AssociativeAlgebraLatticeElem, h::UInt)
  return hash(elem_in_module(x), hash(objectid(parent(x)), h))
end

function Base.deepcopy_internal(x::AssociativeAlgebraLatticeElem, dict::IdDict)
  haskey(dict, x) && return dict[x]
  y = AssociativeAlgebraLatticeElem(parent(x), Base.deepcopy_internal(x.elem_in_module, dict))
  dict[x] = y
  if isdefined(x, :elem_in_ambient)
    y.elem_in_ambient = Base.deepcopy_internal(x.elem_in_ambient, dict)
  end
  return y
end

Base.copy(x::AssociativeAlgebraLatticeElem) = deepcopy(x)

show(io::IO, x::AssociativeAlgebraLatticeElem) = show(io, elem_in_ambient(x))

function elem_in_algebra(x::AssociativeAlgebraLatticeElem)
  @req ambient_space(parent(x)) isa AbstractAssociativeAlgebra "The ambient object is a module"
  return elem_in_ambient(x)
end

function _lattice_element_action(x::AssociativeAlgebraLatticeElem,
                                  a::NCRingElem, side::Symbol)
  L = parent(x)
  @req L.side === side || L.side === :twosided "The lattice does not have this action"
  @req parent(a) === base_ring(L) "The element has a different acting order"
  v, b = elem_in_ambient(x), elem_in_algebra(a)
  return L(side === :right ? v*b : b*v; check = false)
end

*(x::AssociativeAlgebraLatticeElem, a::NCRingElem) =
  _lattice_element_action(x, a, :right)
*(a::NCRingElem, x::AssociativeAlgebraLatticeElem) =
  _lattice_element_action(x, a, :left)
