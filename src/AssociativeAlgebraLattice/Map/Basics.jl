# Choose actual lattice elements spanning its fraction-field span. For a
# pseudo-basis, one nonzero element of each coefficient ideal suffices.
function _lattice_spanning_elements(L::AssociativeAlgebraLattice)
  if _ring_type(coefficient_ring(L)) === _PID
    return basis(L)
  end
  B = elem_type(ambient_space(L))[]
  for p in pseudo_basis(L)
    I = fractional_ideal(p)
    C = I isa NumFieldOrderFractionalIdeal ? absolute_basis(I) : basis(I)
    push!(B, first(C)*element(p))
  end
  return B
end

function _check_lattice_map_action(L::AssociativeAlgebraLattice,
                                   N::AssociativeAlgebraLattice,
                                   f::EmbeddedModuleMap)
  O = base_ring(L)
  O === coefficient_ring(L) && return nothing
  C, D = coefficient_lattice(L), coefficient_lattice(N)
  g = AssociativeAlgebraLatticeMap(C, D, f; check = false)
  B = C.(_lattice_spanning_elements(C))
  sides = L.side === :twosided ? (:left, :right) : (L.side,)
  # Coefficient-linear maps extend to the fraction field, so commutation on
  # spanning elements of the order and source lattice suffices.
  P = AssociativeAlgebraOrders.underlying_lattice(O)
  for side in sides, a in _lattice_spanning_elements(P)
    h = compose(multiplication_map(C, a; side), g)
    k = compose(g, multiplication_map(D, a; side))
    @req all(x -> h(x) == k(x), B) "The map does not respect the order action"
  end
  return nothing
end

domain(f::AssociativeAlgebraLatticeMap) = f.domain

codomain(f::AssociativeAlgebraLatticeMap) = f.codomain

@doc raw"""
    underlying_map(f::AssociativeAlgebraLatticeMap)

Return the underlying embedded-module map.
"""
underlying_map(f::AssociativeAlgebraLatticeMap) = f.underlying_map

ring_map(f::AssociativeAlgebraLatticeMap) = ring_map(underlying_map(f))

function image(f::AssociativeAlgebraLatticeMap, x::AssociativeAlgebraLatticeElem)
  @req parent(x) === domain(f) "Element not in domain"
  return image(underlying_map(f), elem_in_module(x))
end

function image(f::AssociativeAlgebraLatticeMap{<:AssociativeAlgebraLattice, <:AssociativeAlgebraLattice},
               x::AssociativeAlgebraLatticeElem)
  @req parent(x) === domain(f) "Element not in domain"
  m = image(underlying_map(f), elem_in_module(x))
  return AssociativeAlgebraLatticeElem(codomain(f), m)
end

function preimage(f::AssociativeAlgebraLatticeMap, y)
  @req parent(y) === codomain(f) "Element not in codomain"
  m = preimage(underlying_map(f), y)
  return AssociativeAlgebraLatticeElem(domain(f), m)
end

function preimage(f::AssociativeAlgebraLatticeMap{<:AssociativeAlgebraLattice, <:AssociativeAlgebraLattice},
                  y::AssociativeAlgebraLatticeElem)
  @req parent(y) === codomain(f) "Element not in codomain"
  m = preimage(underlying_map(f), elem_in_module(y))
  return AssociativeAlgebraLatticeElem(domain(f), m)
end

function kernel(f::AssociativeAlgebraLatticeMap)
  L = domain(f)
  return _lattice_like(L, kernel(underlying_map(f)))
end

image(f::AssociativeAlgebraLatticeMap) = image(underlying_map(f))

function image(f::AssociativeAlgebraLatticeMap{<:AssociativeAlgebraLattice, <:AssociativeAlgebraLattice})
  N = codomain(f)
  return _lattice_like(N, image(underlying_map(f)))
end

is_injective(f::AssociativeAlgebraLatticeMap) = is_injective(underlying_map(f))

is_surjective(f::AssociativeAlgebraLatticeMap) = is_surjective(underlying_map(f))

is_bijective(f::AssociativeAlgebraLatticeMap) = is_bijective(underlying_map(f))

function AbstractAlgebra.show_map_head(io::IO, f::AssociativeAlgebraLatticeMap)
  @show_name(io, f)
  if codomain(f) isa AssociativeAlgebraLattice
    print(io, "Homomorphism of associative algebra lattices")
  else
    print(io, "Homomorphism from an associative algebra lattice")
  end
end

function AbstractAlgebra.show_map_data(io::IO, f::AssociativeAlgebraLatticeMap)
  L = domain(f)
  _ring_type(coefficient_ring(L)) === _PID || return nothing
  B = basis(L; copy = false)
  isempty(B) && return nothing
  io = pretty(io)
  println(io, "\ndefined by")
  print(io, Indent())
  for i in eachindex(B)
    print(io, B[i], " -> ", f(L(B[i]; check = false)))
    i < length(B) && println(io)
  end
  print(io, Dedent())
  return nothing
end
