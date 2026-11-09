@doc raw"""
    quo(O::AssociativeAlgebraOrder, I::AssociativeAlgebraOrderIdeal, p)
    quo(O::AssociativeAlgebraOrder, p)

Return `(B, f)`, where `B` is the residue-field algebra `O/I` and `f` is
its projection from `O`. Require `I` to be a two-sided ideal of exactly
`O` with `p*O` contained in `I`. The two-argument form uses `I = p*O`.
"""
function quo(O::AssociativeAlgebraOrder,
             I::AssociativeAlgebraOrderIdeal, p)
  @req base_ring(I) === O "The ideal belongs to a different order"
  @req is_left_ideal(I) && is_right_ideal(I) "The ideal must be two-sided"
  _, q = quotient_vector_space(underlying_module(O), underlying_module(I), p)
  return _residue_algebra(O, q)
end

function quo(O::AssociativeAlgebraOrder, p)
  _, q = quotient_vector_space(underlying_module(O), p)
  return _residue_algebra(O, q)
end

StructureConstantAlgebra(O::AssociativeAlgebraOrder,
                        I::AssociativeAlgebraOrderIdeal, p) = quo(O, I, p)

function _residue_algebra(O::AssociativeAlgebraOrder, q::EmbeddedModuleMap)
  V = codomain(q)
  F = base_ring(V)
  r = dim(V)
  # Lift the residue basis to actual order elements. In the Dedekind case,
  # the underlying reduction map includes the coefficient ideals.
  b = [O(preimage(q, v); check = false) for v in basis(V)]
  table = Array{elem_type(F), 3}(undef, r, r, r)
  for i in 1:r, j in 1:r
    table[i, j, :] = EmbeddedModules._reduced_coordinates(
      q, elem_in_module(b[i]*b[j]),
    )
  end
  u = EmbeddedModules._reduced_coordinates(q, elem_in_module(one(O)))
  B = StructureConstantAlgebra(F, table, u)
  return B, _hom(O, _OrderReductionMapData(q, B); check = false)
end
