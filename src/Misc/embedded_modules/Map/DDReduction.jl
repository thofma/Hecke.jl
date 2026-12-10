domain(f::EmbeddedModuleDataDDReduction) = f.domain

codomain(f::EmbeddedModuleDataDDReduction) = f.codomain

ring_map(f::EmbeddedModuleDataDDReduction) = f.ring_map

function image(f::EmbeddedModuleDataDDReduction, x::EmbeddedModuleElem)
  return codomain(f)(_reduced_coordinates(f, x))
end

function _reduced_coordinates(f::EmbeddedModuleDataDDReduction,
                              x::EmbeddedModuleElem)
  @req parent(x) === domain(f) "Element not in domain"
  F = base_ring(codomain(f))
  c = pseudo_coordinates(x; copy = false)
  v = elem_type(F)[image(f.field_map, c[i]/f.local_generators[i])
                   for i in eachindex(c)]
  if f.reduction_matrix !== nothing
    # Eliminate the pivot coordinates modulo N/pM.
    for (i, j) in enumerate(f.pivot_columns)
      a = v[j]
      for k in j:length(v)
        v[k] -= a*f.reduction_matrix[i, k]
      end
    end
  end
  return v[f.basis_columns]
end

function preimage(f::EmbeddedModuleDataDDReduction, y)
  @req parent(y) === codomain(f) "Element not in codomain"
  M = domain(f)
  K = overring(M)
  # Lift using the nonpivot basis vectors of M.
  v = zeros_array(base_ring(codomain(f)), rank(M))
  v[f.basis_columns] = coordinates(y)
  c = elem_type(K)[image(fraction_map(M), preimage(ring_map(f), v[i])) *
                   f.lift_coefficients[i] for i in eachindex(v)]
  return _element_from_coordinates(M, c; check = false)
end

image(f::EmbeddedModuleDataDDReduction) = codomain(f)

kernel(f::EmbeddedModuleDataDDReduction) = f.kernel

is_injective(f::EmbeddedModuleDataDDReduction) = iszero(rank(kernel(f)))

is_surjective(f::EmbeddedModuleDataDDReduction) = true

is_bijective(f::EmbeddedModuleDataDDReduction) = is_injective(f)
