# Actual module generators are needed for relations with torsion targets.
# One fraction-field spanning element per pseudo-basis row is insufficient.
_assignment_generators(M::EmbeddedModule{_PID}) = basis(M)

function _assignment_generators(M::EmbeddedModule{_DD})
  K = overring(M)
  P = basis_pmatrix(M)
  result = elem_type(M)[]
  for (i, I) in enumerate(Hecke.coefficient_ideals(P))
    gs = I isa Hecke.NumFieldOrderFractionalIdeal ? Hecke.gens(I) : basis(I)
    for a in gs
      c = zeros_array(K, rank(M))
      c[i] = K(a)
      push!(result, _element_from_coordinates(M, c; check = false))
    end
  end
  return result
end

function _assignment_presentation(M::EmbeddedModule{_DD}, imgs)
  R, K = ring(M), overring(M)
  n = length(imgs)
  P = embedded_module(R, K, Hecke.identity_matrix(K, n))
  A = zero_matrix(K, n, rank(M))
  for i in eachindex(imgs)
    A[i, :] = pseudo_coordinates(first(imgs[i]); copy = false)
  end
  s = _hom(P, M, A)
  @req image(s) == M "The source elements must generate the domain"
  return s
end

@doc raw"""
    hom(M::EmbeddedModule, X, assignments::Vector{<:Pair})

Construct a coefficient-linear map from assignments `x => y` on module
generators. Require every `x` to have parent `M` and every `y` to have
parent `X`. The source elements must generate `M`, and their relations
must map to zero. The codomain must support the coefficient-ring action.
"""
function hom(M::EmbeddedModule{_DD}, X, imgs::Vector{<:Pair})
  @req all(p -> first(p) isa EmbeddedModuleElem && parent(first(p)) === M,
           imgs) "Source elements must belong to the domain"
  @req all(p -> parent(last(p)) === X, imgs) "Images must belong to the codomain"
  if X isa EmbeddedModule
    @req ring(M) === ring(X) "The modules must have the same coefficient ring"
    @req overring(M) === overring(X) "The modules must have the same overring"
  end
  s = _assignment_presentation(M, imgs)
  if X isa EmbeddedModule
    B = zero_matrix(overring(M), length(imgs), rank(X))
    for i in eachindex(imgs)
      B[i, :] = pseudo_coordinates(last(imgs[i]); copy = false)
    end
    # Both modules are torsion-free, so relations can be checked over K.
    fl, A = can_solve_with_solution(matrix(data(s)), B; side = :right)
    @req fl "Map not well-defined"
    return _hom(M, X, A)
  end
  ys = elem_type(X)[last(p) for p in imgs]
  # GenOrd elements do not implicitly act on elements of their field.
  # Record the natural coefficient embedding when the target is over K.
  K = overring(M)
  sigma = if X === K || base_ring(X) === K
    Hecke.map_from_func(ring(M), K, a -> image(fraction_map(M), a))
  else
    identity
  end
  d = EmbeddedModuleMapDDPresentationData(M, X, s, sigma, ys)
  # M is the quotient of the free source by ker(s). Its pseudo-basis
  # coefficient ideals must all contribute to the relation checks.
  for z in _assignment_generators(kernel(s))
    @req iszero(_assignment_image(d, ambient_coordinates(z))) "Map not well-defined"
  end
  return EmbeddedModuleMap(M, X, d)
end

domain(f::EmbeddedModuleMapDDPresentationData) = f.domain
codomain(f::EmbeddedModuleMapDDPresentationData) = f.codomain
ring_map(f::EmbeddedModuleMapDDPresentationData) = f.ring_map

function _assignment_image(f::EmbeddedModuleMapDDPresentationData, c)
  P = domain(f.presentation)
  y = zero(codomain(f))
  for i in eachindex(c)
    a = ring(P)(c[i])
    y += ring_map(f)(a)*f.images[i]
  end
  return y
end

function image(f::EmbeddedModuleMapDDPresentationData, x::EmbeddedModuleElem)
  @req parent(x) === domain(f) "Element not in domain"
  c = pseudo_coordinates(preimage(f.presentation, x))
  return _assignment_image(f, c)
end
