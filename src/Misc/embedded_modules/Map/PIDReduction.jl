# Some native PID residue maps do not retain the defining ideal.
struct _PIDResidueMap{R, F, T, I} <: Map{R, F, HeckeMap, _PIDResidueMap}
  map::T
  kernel::I

  function _PIDResidueMap(f::Map{R, F}, I) where {R, F}
    return new{R, F, typeof(f), typeof(I)}(f, I)
  end
end

domain(f::_PIDResidueMap) = domain(f.map)
codomain(f::_PIDResidueMap) = codomain(f.map)
kernel(f::_PIDResidueMap) = f.kernel
image(f::_PIDResidueMap, x) = image(f.map, x)
preimage(f::_PIDResidueMap, y) = preimage(f.map, y)

function _pid_residue_map(R, p)
  _, f = residue_field(R, p)
  return _PIDResidueMap(f, ideal(R, p))
end

_pid_residue_prime(f::Map) = _pid_prime_generator(kernel(f))
_pid_residue_prime(f::Hecke.Generic.EuclideanRingResidueMap{ZZRing, <:Hecke.Field}) =
  Hecke.characteristic(codomain(f))

domain(f::EmbeddedModuleDataPIDReduction) = f.domain

codomain(f::EmbeddedModuleDataPIDReduction) = f.codomain

ring_map(f::EmbeddedModuleDataPIDReduction) = f.ring_map

function image(f::EmbeddedModuleDataPIDReduction, x::EmbeddedModuleElem)
  return codomain(f)(_reduced_coordinates(f, x))
end

function _reduced_coordinates(f::EmbeddedModuleDataPIDReduction,
                              x::EmbeddedModuleElem)
  @req parent(x) === domain(f) "Element not in domain"
  F = base_ring(codomain(f))
  c = elem_type(F)[image(ring_map(f), a)
                   for a in coordinates(x; copy = false)]
  if f.projection_matrix !== nothing
    c = c * f.projection_matrix
  end
  return c
end

function preimage(f::EmbeddedModuleDataPIDReduction, y)
  @req parent(y) === codomain(f) "Element not in codomain"
  M = domain(f)
  R = ring(M)
  v = coordinates(y)
  if f.section_matrix !== nothing
    v = v * f.section_matrix
  end
  c = elem_type(R)[preimage(ring_map(f), a) for a in v]
  return _element_from_coordinates(M, c; check = false)
end

image(f::EmbeddedModuleDataPIDReduction) = codomain(f)

kernel(f::EmbeddedModuleDataPIDReduction) = f.kernel

is_injective(f::EmbeddedModuleDataPIDReduction) = iszero(rank(kernel(f)))

is_surjective(f::EmbeddedModuleDataPIDReduction) = true

is_bijective(f::EmbeddedModuleDataPIDReduction) = is_injective(f)
