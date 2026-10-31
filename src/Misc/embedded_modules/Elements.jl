element(p::PseudoElement) = p.elem
fractional_ideal(p::PseudoElement) = p.ideal

_pseudo_element(elem, R::Ring) = _pseudo_element(elem, R, _ring_type(R))

function _pseudo_element(elem, R::Ring, ::Type{_PID})
  return PseudoElement(elem, nothing)
end

function _pseudo_element(elem, id)
  return PseudoElement(elem, id)
end

function _pseudo_element(elem, R::Ring, ::Type{_DD})
  return PseudoElement(elem, Hecke.fractional_ideal(ideal(R, one(R))))
end

function Base.:(*)(x::PseudoElement, y::PseudoElement)
  return PseudoElement(x.elem * y.elem, x.ideal === nothing ? nothing : x.ideal * y.ideal)
end

parent(x::EmbeddedModuleElem) = x.mod

elem_type(::Type{EmbeddedModule{S, R, K}}) where {S, R, K} = EmbeddedModuleElem{EmbeddedModule{S, R, K}, R, K}

elem_type(M::EmbeddedModule) = elem_type(typeof(M))

parent_type(::Type{EmbeddedModuleElem{S, R, K}}) where {S, R, K} = S

_coordinate_ring(M::EmbeddedModule{_PID}) = ring(M)

_coordinate_ring(M::EmbeddedModule{_DD}) = overring(M)

function Base.deepcopy_internal(x::EmbeddedModuleElem, dict::IdDict)
  haskey(dict, x) && return dict[x]
  y = EmbeddedModuleElem(parent(x))
  dict[x] = y
  isdefined(x, :coords) && (y.coords = Base.deepcopy_internal(x.coords, dict))
  isdefined(x, :ambientcoords) && (y.ambientcoords = Base.deepcopy_internal(x.ambientcoords, dict))
  isdefined(x, :pseudocoords) && (y.pseudocoords = Base.deepcopy_internal(x.pseudocoords, dict))
  return y
end

function _element_from_ambient_coordinates(M::EmbeddedModule{S, T, OverringType}, x::Vector; check::Bool = true) where {S, T, OverringType}
  z = EmbeddedModuleElem(M)
  @assert eltype(x) === elem_type(OverringType)
  @req length(x) == ambient_rank(M) "The ambient coordinates have the wrong length"
  z.ambientcoords = x
  if check
    fl, c = _in(x, M, Val(true))
    @req fl "Element not contained in module"
    z.coords = c
  end
  return z
end

function _element_from_coordinates(M::EmbeddedModule{S, RingType, OverringType}, x::MatElem; check::Bool = true) where {S, RingType, OverringType}
  @req nrows(x) == 1 "The coordinate matrix must have one row"
  return _element_from_coordinates(M, x[1, :]; check)
end

function _element_from_coordinates(M::EmbeddedModule{S, RingType, OverringType}, x::Vector; check::Bool = true) where {S, RingType, OverringType}
  z = EmbeddedModuleElem(M)
  C = _coordinate_ring(M)
  @assert eltype(x) === elem_type(C)
  @req length(x) == rank(M) "The coordinates have the wrong length"
  if check
    @req all(c -> parent(c) === C, x) "The coordinates have the wrong base ring"
    if S === _DD
      I = Hecke.coefficient_ideals(basis_pmatrix(M))
      @req all(i -> x[i] in I[i], eachindex(x)) "The coordinates do not belong to the coefficient ideals"
    end
  end
  z.coords = x
  return z
end

function _element(M::EmbeddedModule, x, y; check::Bool = false)
  if x === nothing
    @assert y !== nothing
    return _element_from_ambient_coordinates(M, y; check)
  elseif y === nothing
    return _element_from_coordinates(M, x; check)
  else
    return _element_from_coordinates_and_ambient_coordinates(M, x, y; check)
  end
end

function _element_from_coordinates_and_ambient_coordinates(M::EmbeddedModule{S, RingType, OverringType}, x::Vector, y::Vector; check::Bool = true) where {S, RingType, OverringType}
  z = _element_from_coordinates(M, x; check)
  @assert eltype(y) === elem_type(OverringType)
  @req length(y) == ambient_rank(M) "The ambient coordinates have the wrong length"
  z.ambientcoords = y
  if check
    fl, c = _in(y, M, Val(true))
    @req fl && c == x "The coordinates do not agree with the ambient coordinates"
  end
  return z
end

function zero(M::EmbeddedModule{S, RingType, OverringType}) where {S, RingType, OverringType}
  return _element_from_ambient_coordinates(M, zeros_array(overring(M), ambient_rank(M)); check = false)
end

function _coordinates(x::EmbeddedModuleElem; copy::Bool = true)
  if !isdefined(x, :coords)
    fl, c = _in(x.ambientcoords, x.mod, Val(true))
    !fl && error("internal error: element not in module")
    x.coords = c
  end
  r = x.coords::Vector{elem_type(_coordinate_ring(parent(x)))}
  return copy ? deepcopy(r) : r
end

@doc raw"""
    coordinates(x::EmbeddedModuleElem; copy = true)

Return the coordinates of `x` in the coefficient-ring basis of its PID module.
Throw an error for Dedekind modules; use `pseudo_coordinates` instead.
Return a copy unless `copy` is `false`.
"""
coordinates(x::EmbeddedModuleElem{<:EmbeddedModule{_PID}}; copy::Bool = true) =
  _coordinates(x; copy)

function coordinates(x::EmbeddedModuleElem{<:EmbeddedModule{_DD}};
                     copy::Bool = true)
  throw(ArgumentError("Use pseudo_coordinates for Dedekind module elements"))
end

@doc raw"""
    pseudo_coordinates(x::EmbeddedModuleElem; copy = true)

Return the coordinates of `x` in the pseudo-basis of its Dedekind module `M`.
The entries lie in `overring(M)` and in the respective coefficient ideals of
`basis_pmatrix(M)`. If `c` is the result, then `c*matrix(basis_pmatrix(M))`
is the vector of ambient coordinates of `x`.
Return a copy unless `copy` is `false`.
"""
pseudo_coordinates(x::EmbeddedModuleElem{<:EmbeddedModule{_DD}};
                   copy::Bool = true) = _coordinates(x; copy)

function ambient_coordinates(x::EmbeddedModuleElem{<:Any, RingType, OverringType}; copy::Bool = true) where {RingType, OverringType}
  if !isdefined(x, :ambientcoords)
    M = parent(x)
    B = matrix(_basis_data(M))
    c = elem_type(OverringType)[image(fraction_map(M), a)
                               for a in _coordinates(x; copy = false)]
    x.ambientcoords = c * B
  end
  r = x.ambientcoords::Vector{elem_type(OverringType)}
  return copy ? deepcopy(r) : r
end

function Base.show(io::IO, x::EmbeddedModuleElem)
  print(io, ambient_coordinates(x))
end

function Base.:(*)(a::Union{Integer, Rational, RingElem}, x::EmbeddedModuleElem)
  M = parent(x)
  r = ring(M)(a)
  c = isdefined(x, :coords) ? _coordinate_ring(M)(r) .* x.coords : nothing
  if isdefined(x, :ambientcoords)
    s = image(fraction_map(M), r)
    v = s .* x.ambientcoords
  else
    v = nothing
  end
  return _element(M, c, v)
end

Base.:(*)(x::EmbeddedModuleElem, a::Union{Integer, Rational, RingElem}) = a * x

function Base.:(+)(x::EmbeddedModuleElem, y::EmbeddedModuleElem)
  @req parent(x) === parent(y) "Elements must have the same parent"
  c = if isdefined(x, :coords) && isdefined(y, :coords)
    x.coords + y.coords
  else
    nothing
  end
  v = if isdefined(x, :ambientcoords) && isdefined(y, :ambientcoords)
    x.ambientcoords + y.ambientcoords
  else
    nothing
  end
  if c === nothing && v === nothing
    v = ambient_coordinates(x) + ambient_coordinates(y)
  end
  return _element(parent(x), c, v)
end

Base.:(-)(x::EmbeddedModuleElem) = -1 * x

Base.:(-)(x::EmbeddedModuleElem, y::EmbeddedModuleElem) = x + (-y)

function ==(x::EmbeddedModuleElem, y::EmbeddedModuleElem)
  parent(x) === parent(y) || return false
  if isdefined(x, :coords) && isdefined(y, :coords)
    return x.coords == y.coords
  end
  return ambient_coordinates(x) == ambient_coordinates(y)
end

function Base.iszero(x::EmbeddedModuleElem)
  return all(iszero, isdefined(x, :coords) ? x.coords : x.ambientcoords)
end

function Base.hash(x::EmbeddedModuleElem, h::UInt)
  return hash(ambient_coordinates(x), hash(objectid(parent(x)), h))
end
