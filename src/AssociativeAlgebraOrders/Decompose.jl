@doc raw"""
    product_decomposition(O::AssociativeAlgebraOrder)

Return the product decomposition of the maximal order `O` in a commutative
semisimple algebra into native maximal orders. Use the field components of
`product_decomposition(Field, algebra(O))`, with the same ordering and field
parents. Repeated calls return the same decomposition and component orders.
"""
function product_decomposition(O::AssociativeAlgebraOrder{R}) where {R}
  A = algebra(O)
  @req is_commutative(A) "The algebra must be commutative"
  @req is_maximal(O) "The order must be maximal"
  D = product_decomposition(Hecke.Field, A)
  C = Hecke.order_type(eltype(components(D)), R)
  P = AssociativeAlgebraOrderMap{typeof(O), C}
  return get_attribute!(O, :product_decomposition) do
    orders, projections = C[], P[]
    xs = [O(x; check = false) for x in Hecke.gens(underlying_module(O))]
    for i in eachindex(components(D))
      f = projection(D, i)
      S = image(f, O)
      # The image of a maximal order in a field component is maximal.
      S.is_maximal = 1
      push!(orders, S)
      push!(projections, hom(O, S,
        [x => S(f(elem_in_algebra(x; copy = false))) for x in xs];
        check = false))
    end
    # Primitive central idempotents are integral. Maximality puts them in O,
    # and each factor is the integral closure of R in its component field.
    return OrderProductDecomposition(O, D, orders, projections)
  end::OrderProductDecomposition{typeof(O), typeof(D), C, P}
end

@doc raw"""
    order(D::OrderProductDecomposition)

Return the order expressed as a product by `D`.
"""
Hecke.order(D::OrderProductDecomposition) = D.order

@doc raw"""
    components(D::OrderProductDecomposition)

Return the ordered native maximal orders in `D`.
"""
components(D::OrderProductDecomposition) = D.components

@doc raw"""
    projection(D::OrderProductDecomposition, i::Int)

Return the unital surjective order map onto the `i`-th component of `D`.
"""
projection(D::OrderProductDecomposition, i::Int) = D.projections[i]

@doc raw"""
    decompose(D::OrderProductDecomposition, x::AssociativeAlgebraOrderElem)
    decompose(D::OrderProductDecomposition, I::AssociativeAlgebraOrderIdeal)

Return the component images of `x` or `I`. Require its order to be exactly
`order(D)`. Ideal components retain their native integral ideal types.
"""
function decompose(D::OrderProductDecomposition{O, A, C},
                   x::AssociativeAlgebraOrderElem) where {O, A, C}
  @req parent(x) === Hecke.order(D) "The element belongs to a different order"
  return elem_type(C)[p(x) for p in D.projections]
end

function decompose(D::OrderProductDecomposition{O, A, C},
                   I::AssociativeAlgebraOrderIdeal) where {O, A, C}
  @req base_ring(I) === Hecke.order(D) "The ideal belongs to a different order"
  return ideal_type(C)[image(p, I) for p in D.projections]
end

@doc raw"""
    assemble(D::OrderProductDecomposition, values::AbstractVector)

Return the unique element or integral ideal of `order(D)` with the given
component images. Require one element or integral ideal from each exact
component order. For ideals $J_i$ and component projections $p_i$, return
$\bigcap_i p_i^{-1}(J_i)$.

For factored component ideals, return a factored ideal, preserving integer
exponents.
"""
function assemble(D::OrderProductDecomposition,
                  values::AbstractVector{<:NCRingElement})
  @req length(values) == length(components(D)) "Require one value per component"
  for (S, x) in zip(components(D), values)
    @req parent(x) === S "The element belongs to a different component order"
  end
  A = D.algebra_decomposition
  F = eltype(components(A))
  xs = elem_type(F)[Hecke.field(parent(x))(x) for x in values]
  return Hecke.order(D)(assemble(A, xs))
end

function assemble(D::OrderProductDecomposition,
                  ideals::AbstractVector{<:Union{Hecke.NumFieldOrderIdeal,
                                                Hecke.GenOrdIdl}})
  @req length(ideals) == length(components(D)) "Require one ideal per component"
  O = Hecke.order(D)
  result = twosided_ideal(O, one(O))
  for (p, J) in zip(D.projections, ideals)
    result = intersect(result, preimage(p, J))
  end
  return result
end

function assemble(D::OrderProductDecomposition,
                  ideals::AbstractVector{<:Hecke.FacElem})
  @req length(ideals) == length(components(D)) "Require one ideal per component"
  result = Hecke.FacElemMon(Hecke.IdealSet(Hecke.order(D)))()
  for (p, J) in zip(D.projections, ideals)
    result *= preimage(p, J)
  end
  return result
end
