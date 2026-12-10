@doc raw"""
    image(f::ModAlgHom, L::AssociativeAlgebraLattice)

Return the image of `L` under the ambient module map `f`, preserving its
coefficient ring and order action. Require `ambient_space(L) === domain(f)`.
"""
function image(f::ModAlgHom,
               L::AssociativeAlgebraLattice{S, V}) where {S, V <: ModAlgAss}
  @req ambient_space(L) === domain(f) "The lattice has a different ambient module"
  N = EmbeddedModules.linear_image(underlying_module(L), matrix(f);
                                   overstructure = codomain(f))
  return AssociativeAlgebraLattice(codomain(f), base_ring(L), N;
                                    side = L.side, check = false)
end

@doc raw"""
    endomorphism_ring(f::EndAlgMap, L::AssociativeAlgebraLattice)
    endomorphism_ring(L::AssociativeAlgebraLattice)

Return the order of ambient algebra-module endomorphisms preserving `L`.
Require a full lattice in the module underlying `f`. The one-argument
form uses `endomorphism_algebra(ambient_space(L))`.
"""
function endomorphism_ring(f::EndAlgMap,
                           L::AssociativeAlgebraLattice{S, V}) where
                          {S, V <: ModAlgAss}
  @req ambient_space(L) === f.V "The map has a different underlying module"
  @req is_full_lattice(L) "The lattice must have full rank"
  E = domain(f)
  O = get_attribute!(L, :endomorphism_ring) do
    action = (e, v) -> v*matrix(E(e))
    # These are the same integrality constraints as the legacy saturated
    # Hom lattice, expressed without a free coefficient basis.
    M = underlying_module(L)
    N = EmbeddedModules.bilinear_preimage(M, M, action, dim(E);
                                          overstructure = E)
    AssociativeAlgebraOrders.order(E, coefficient_ring(L), N; check = false)
  end
  @req algebra(O) === E "The cached order belongs to a different endomorphism algebra"
  return O
end

function endomorphism_ring(L::AssociativeAlgebraLattice{S, V}) where
                           {S, V <: ModAlgAss}
  W = ambient_space(L)
  if iszero(dim(W))
    # The general endomorphism-algebra constructor expects a nonempty
    # matrix basis. In dimension zero use the canonical zero matrix algebra,
    # retaining the same cache as endomorphism_algebra(W).
    f = get_attribute!(W, :endomorphism_algebra) do
      EndAlgMap(matrix_algebra(coefficient_ring(W), 0), W)
    end
  else
    _, f = endomorphism_algebra(W)
  end
  return endomorphism_ring(f, L)
end

function _hom_space_as_ideal(L::AssociativeAlgebraLattice{S, V},
                             M::AssociativeAlgebraLattice{T, W}) where
                            {S, T, V <: ModAlgAss, W <: ModAlgAss}
  _check_compatible(L, M)
  @req base_ring(L) isa AssociativeAlgebraOrder "The lattices must have an acting order"
  @req is_full_lattice(L) && is_full_lattice(M) "The lattices must have full rank"
  O = endomorphism_ring(M)
  E, f = endomorphism_algebra(ambient_space(M))
  action = (e, v) -> v*matrix(E(e))
  H = EmbeddedModules.bilinear_preimage(underlying_module(M),
        underlying_module(L), action, dim(E); overstructure = E)
  # With row vectors, postcomposition is right multiplication. Thus
  # Hom(L, M) is a right ideal of End(M), possibly fractional.
  I = lattice(E, O, H; side = :right, check = false)
  return E, f, O, I
end

@doc raw"""
    is_locally_isomorphic_with_isomorphism(L::AssociativeAlgebraLattice,
                                          M::AssociativeAlgebraLattice, p)

Return `(flag, f)`, testing whether `L` and `M` are isomorphic at `p`.
Require full right lattices over the same order in the same algebra module.
When `flag` is true, `f` is an ambient module isomorphism satisfying
`is_equal_locally(image(f, L), M, p)`. It need not map `L` onto `M` globally.
When `flag` is false, the returned map is the zero map.
"""
function is_locally_isomorphic_with_isomorphism(
           L::AssociativeAlgebraLattice{S, V},
           M::AssociativeAlgebraLattice{T, W}, p) where
          {S, T, V <: ModAlgAss, W <: ModAlgAss}
  E, f, _, I = _hom_space_as_ideal(L, M)
  if iszero(dim(ambient_space(L)))
    # The unique endomorphism of the zero module is its identity.
    quotient_vector_space(underlying_module(L), p)
    return true, zero_map(ambient_space(L), ambient_space(M))
  end
  # Hofmann and Johnston, Computing isomorphisms between lattices,
  # Proposition 3.7 and Section 8.4, https://doi.org/10.1090/mcom/3543:
  # a generator of Hom(L, M) over End(M) is a candidate isomorphism.
  # As in ModAlgAssLat, its image must still be checked.
  flag, alpha = is_locally_free_with_data(I, p; side = :right)
  if flag
    g = image(f, alpha)
    if !iszero(det(matrix(g))) && is_equal_locally(image(g, L), M, p)
      return true, g
    end
  end
  return false, image(f, zero(E))
end

@doc raw"""
    is_locally_isomorphic(L::AssociativeAlgebraLattice,
                          M::AssociativeAlgebraLattice, p)

Return whether the full right lattices `L` and `M` over the same order
in the same algebra module are isomorphic at `p`.
"""
function is_locally_isomorphic(L::AssociativeAlgebraLattice{S, V},
                               M::AssociativeAlgebraLattice{T, W}, p) where
                              {S, T, V <: ModAlgAss, W <: ModAlgAss}
  return first(is_locally_isomorphic_with_isomorphism(L, M, p))
end
