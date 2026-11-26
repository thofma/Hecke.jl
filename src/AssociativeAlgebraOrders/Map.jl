domain(f::AssociativeAlgebraOrderMap) = f.domain
codomain(f::AssociativeAlgebraOrderMap) = f.codomain

codomain(d::_GenericOrderMapData) = codomain(d.q)
codomain(d::Union{_OrderToOrderMapData, _OrderReductionMapData,
                  _OrderQuotientMapData}) = d.target
_module_map(d::_OrderMapData) = d.q
_module_map(d::_OrderQuotientMapData) = d.target.projection
ring_map(f::AssociativeAlgebraOrderMap) = ring_map(_module_map(f.data))

image(d::_GenericOrderMapData, x::EmbeddedModuleElem) = d.q(x)

function image(d::_OrderToOrderMapData, x::EmbeddedModuleElem)
  return EmbeddedModules._order_element(d.target, d.q(x); check = false)
end

function image(d::_OrderReductionMapData, x::EmbeddedModuleElem)
  return d.target(EmbeddedModules._reduced_coordinates(d.q, x))
end

function image(d::_OrderQuotientMapData, x::EmbeddedModuleElem)
  return AssociativeAlgebraOrderQuotientElem(d.target, _module_map(d)(x))
end

preimage(d::_GenericOrderMapData, y::NCRingElement) = preimage(d.q, y)

function preimage(d::_OrderToOrderMapData, y::NCRingElement)
  R = EmbeddedModules.ring(codomain(d.q))
  return preimage(d.q, elem_in_module(y, R))
end

function preimage(d::_OrderReductionMapData, y::AbstractAssociativeAlgebraElem)
  V = codomain(d.q)
  return preimage(d.q, V(coefficients(y)))
end

preimage(d::_OrderQuotientMapData, y::AssociativeAlgebraOrderQuotientElem) =
  preimage(_module_map(d), y.elem)

function _hom(O::AssociativeAlgebraOrder, d::_OrderMapData; check::Bool = true)
  @req domain(_module_map(d)) === underlying_module(O) "The map has the wrong domain module"
  C = codomain(d)
  f = AssociativeAlgebraOrderMap(O, C, d)
  if check
    @req f(one(O)) == one(C) "The map must preserve the identity"
    # These are actual coefficient-module generators, including all
    # coefficient ideals. Fraction-field spanning elements do not suffice
    # when the target has torsion, as in residue-algebra maps.
    xs = [O(x; check = false) for x in
          EmbeddedModules._assignment_generators(underlying_module(O))]
    for x in xs, y in xs
      @req f(x*y) == f(x)*f(y) "The map must preserve multiplication"
    end
  end
  return f
end

@doc raw"""
    hom(O::AssociativeAlgebraOrder, C::NCRing,
        assignments::Vector{<:Pair}; check = true)

Construct a ring homomorphism from assignments `x => y` on coefficient-module
generators of `O`. Require each `x` to have parent `O` and each `y` to have
parent `C`. The assignments must respect the coefficient-ring action and
module relations. With `check = true`, verify multiplication and the identity.
"""
function hom(O::AssociativeAlgebraOrder, C::NCRing,
             imgs::Vector{<:Pair}; check::Bool = true)
  @req all(p -> first(p) isa AssociativeAlgebraOrderElem &&
                parent(first(p)) === O, imgs) "Source elements must belong to the domain"
  @req all(p -> parent(last(p)) === C, imgs) "Images must belong to the codomain"
  M = underlying_module(O)
  if C isa Union{AssociativeAlgebraOrder, Hecke.NumFieldOrder, Hecke.GenOrd}
    R = base_ring(O)
    N = underlying_module(C, R)
    pairs = Pair{elem_type(M), elem_type(N)}[
      elem_in_module(x) => elem_in_module(y, R) for (x, y) in imgs]
    return _hom(O, _OrderToOrderMapData(hom(M, N, pairs), C); check)
  end
  pairs = Pair{elem_type(M), elem_type(C)}[
    elem_in_module(x) => y for (x, y) in imgs]
  return _hom(O, _GenericOrderMapData(hom(M, C, pairs)); check)
end

function image(f::AssociativeAlgebraOrderMap, x::AssociativeAlgebraOrderElem)
  @req parent(x) === domain(f) "The element belongs to a different order"
  return image(f.data, elem_in_module(x))::elem_type(codomain(f))
end

function preimage(f::AssociativeAlgebraOrderMap, y::NCRingElement)
  @req parent(y) === codomain(f) "The element belongs to a different codomain"
  O = domain(f)
  x = preimage(f.data, y)::elem_type(underlying_module(O))
  return O(x; check = false)
end

function kernel(f::AssociativeAlgebraOrderMap)
  O = domain(f)
  M = kernel(_module_map(f.data))::typeof(underlying_module(O))
  L = lattice(algebra(O), base_ring(O), M)
  return ideal(O, L; side = :twosided, check = false)
end

image(f::AssociativeAlgebraOrderMap) = image(f.data)
image(d::_GenericOrderMapData) = image(d.q)
image(d::_OrderReductionMapData) = d.target
image(d::_OrderQuotientMapData) = d.target

function image(d::_OrderToOrderMapData)
  # An image need not have full rank or be an ideal of the codomain.
  C = d.target
  if C isa AssociativeAlgebraOrder
    return lattice(algebra(C), base_ring(C), image(d.q))
  end
  @req is_surjective(d.q) "A field order image requires a surjective map"
  return C
end

@doc raw"""
    image(f::AbsAlgAssToNfAbsMor, O::AssociativeAlgebraOrder)

Return the exact image of `O` as a native order in `codomain(f)`, over the
same coefficient ring. Require `f` to be a surjective algebra homomorphism
with `domain(f) === algebra(O)` and the native order construction to be
supported.
"""
function image(f::Hecke.AbsAlgAssToNfAbsMor, O::AssociativeAlgebraOrder)
  @req domain(f) === algebra(O) "The order has a different ambient algebra"
  K = codomain(f)
  M = EmbeddedModules.linear_image(underlying_module(O), f.mat;
                                   overstructure = K)
  @req rank(M) == ambient_rank(M) "The map must be surjective"
  return _order_from_module(K, M)
end

function _order_from_module(K, M::EmbeddedModule)
  R = EmbeddedModules.ring(M)
  # M defines a unital order. Since R is integrally closed, its only finite
  # unital overring inside its fraction field is R itself.
  K === EmbeddedModules.overring(M) && return R
  return _order_from_module(Hecke.order_type(K, R), K, M)
end

function _order_from_module(::Type{<:Hecke.AbsNumFieldOrder}, K, M)
  return Hecke.order(K, EmbeddedModules._basis_data(M); check = false)
end

function _order_from_module(::Type{<:Hecke.RelNumFieldOrder}, K, M)
  R = EmbeddedModules.ring(M)
  # Use the coefficient-ideal representation of the native order type.
  if !(R isa Hecke.order_type(Hecke.base_field(K)))
    R = Hecke.maximal_order(Hecke.base_field(K))
  end
  B = EmbeddedModules._basis_data(EmbeddedModules._basis_data(M), R)
  return Hecke.order(K, B)
end

function _order_from_module(::Type{<:Hecke.GenOrd}, K, M)
  R = EmbeddedModules.ring(M)
  B = EmbeddedModules._basis_data(M)
  # The empty shell uses the native field basis as its coordinate basis.
  E = Hecke.GenOrd(R, K, true)
  return Hecke.order(E, B, one(EmbeddedModules.overring(M)); check = false)
end

function _check_order_map_lattice(L::AssociativeAlgebraLattice,
                                  O::AssociativeAlgebraOrder)
  @req ambient_space(L) === algebra(O) "The lattice has the wrong ambient algebra"
  @req coefficient_ring(L) === base_ring(O) "The lattice has the wrong coefficient ring"
end

@doc raw"""
    (f::AbsAlgAssMor)(D::AssociativeAlgebraOrderIdeal)

Return the exact image of `D` as a coefficient lattice in `codomain(f)`.
Require `algebra(D)` to be `domain(f)` and both algebras to be over the
same scalar field.
"""
function (f::AbsAlgAssMor)(D::AssociativeAlgebraOrderIdeal)
  @req domain(f) === algebra(D) "The ideal has a different ambient algebra"
  @req isdefined(f, :mat) "The algebra morphism has no coordinate matrix"
  A = codomain(f)
  R = base_ring(base_ring(D))
  M = EmbeddedModules.linear_image(underlying_module(D), f.mat;
                                   overstructure = A)
  return lattice(A, R, M)
end

@doc raw"""
    image(f::AssociativeAlgebraOrderMap, L::AssociativeAlgebraLattice)

For a map between `AssociativeAlgebraOrder`s, return the exact image of `L`
as a coefficient lattice in the target algebra. Require `L` to be contained
in `domain(f)` and to have the same ambient algebra and coefficient ring.
"""
function image(f::AssociativeAlgebraOrderMap, L::AssociativeAlgebraLattice)
  O, C = domain(f), codomain(f)
  @req C isa AssociativeAlgebraOrder "Lattice images require a map between orders"
  _check_order_map_lattice(L, O)
  q = _module_map(f.data)
  i = EmbeddedModules.inclusion_map(underlying_module(L), domain(q))
  N = image(Hecke.compose(i, q))::typeof(underlying_module(C))
  return lattice(algebra(C), base_ring(C), N)
end

@doc raw"""
    preimage(f::AssociativeAlgebraOrderMap, L::AssociativeAlgebraLattice)

For a map between `AssociativeAlgebraOrder`s, return the coefficient lattice
of elements of `domain(f)` mapping into `L`. Require `L` to have the same
ambient algebra and coefficient ring as `codomain(f)`. Allow `L` to extend
outside that order.
"""
function preimage(f::AssociativeAlgebraOrderMap, L::AssociativeAlgebraLattice)
  O, C = domain(f), codomain(f)
  @req C isa AssociativeAlgebraOrder "Lattice preimages require a map between orders"
  _check_order_map_lattice(L, C)
  N = intersect(underlying_module(L), underlying_module(C))
  M = preimage(_module_map(f.data), N)::typeof(underlying_module(O))
  return lattice(algebra(O), base_ring(O), M)
end

@doc raw"""
    image(f::AssociativeAlgebraOrderMap, I::AssociativeAlgebraOrderIdeal)

Return the exact image of `I` as an ideal of `codomain(f)`, preserving its
sidedness. Require `I` to be an ideal of exactly `domain(f)` and `f` to
map between orders or be a residue projection. For a map between orders,
require the image to be stable under the target order on those sides.
"""
function image(f::AssociativeAlgebraOrderMap, I::AssociativeAlgebraOrderIdeal)
  @req base_ring(I) === domain(f) "The ideal belongs to a different order"
  left, right = is_left_ideal(I), is_right_ideal(I)
  @req left || right "The ideal must be a left or right ideal"
  side = left ? (right ? :twosided : :left) : :right
  C = codomain(f)
  if C isa AssociativeAlgebraOrder
    return ideal(C, image(f, coefficient_lattice(I)); side)
  end
  d = f.data
  if C isa Union{Hecke.NumFieldOrder, Hecke.GenOrd}
    @req d isa _OrderToOrderMapData "The map must have an order target"
    q = d.q
    i = EmbeddedModules.inclusion_map(underlying_module(I), domain(q))
    M = image(Hecke.compose(i, q))
    return EmbeddedModules._ideal_from_module(C, M)::ideal_type(C)
  end
  @req d isa _OrderReductionMapData "Ideal images require a map between orders or a residue projection"
  return image(d, I; side)
end

@doc raw"""
    preimage(f::AssociativeAlgebraOrderMap, J::Union{NumFieldOrderIdeal, GenOrdIdl})

Return the integral ideal of `domain(f)` mapping into the native order
ideal `J`. Require `order(J) === codomain(f)`.
"""
function preimage(f::AssociativeAlgebraOrderMap,
                  J::Union{Hecke.NumFieldOrderIdeal, Hecke.GenOrdIdl})
  @req Hecke.order(J) === codomain(f) "The ideal belongs to a different order"
  d = f.data
  @req d isa _OrderToOrderMapData "The map must have an order target"
  L = underlying_module(J, base_ring(domain(f)))
  M = preimage(d.q, L)
  return AssociativeAlgebraOrderIdeal(domain(f), M;
                                      side = :twosided, check = false)
end

@doc raw"""
    preimage(f::AssociativeAlgebraOrderMap, J::FacElem{<:Union{NumFieldOrderIdeal, GenOrdIdl}})

Return the factored ideal with the component ideal `J` and unit ideals in
the other components. Require a surjective map from a maximal order onto
the native order of `J`.
"""
function preimage(f::AssociativeAlgebraOrderMap,
                  J::Hecke.FacElem{<:Union{Hecke.NumFieldOrderIdeal,
                                         Hecke.GenOrdIdl}})
  @req Hecke.order(parent(J)) === codomain(f) "The ideals belong to a different order"
  @req is_maximal(domain(f)) && is_surjective(f) "Require a surjective map from a maximal order"
  result = Hecke.FacElemMon(Hecke.IdealSet(domain(f)))()
  for (I, e) in J
    Hecke.add_to_key!(result.fac, preimage(f, I), e)
  end
  return result
end

function image(d::_OrderReductionMapData, I::AssociativeAlgebraOrderIdeal;
               side::Symbol)
  B, q = d.target, d.q
  M = underlying_module(I)
  i = EmbeddedModules.inclusion_map(M, domain(q))
  xs = EmbeddedModules._assignment_generators(M)
  A = zero_matrix(base_ring(B), length(xs), dim(B))
  for (j, x) in enumerate(xs)
    A[j, :] = EmbeddedModules._reduced_coordinates(q, i(x))
  end
  # Coefficient reduction is surjective, so the row span is the exact image.
  return Hecke._ideal_from_matrix(B, A; side)
end

preimage(d::_OrderToOrderMapData, J::AssociativeAlgebraOrderIdeal) =
  preimage(d.q, underlying_module(J))

preimage(d::_OrderReductionMapData, J::AbsAlgAssIdl) =
  preimage(d.q, basis_matrix(J; copy = false))

@doc raw"""
    preimage(f::AssociativeAlgebraOrderMap, J::AssociativeAlgebraOrderIdeal)

Return the integral two-sided ideal of `domain(f)` mapping into `J`.
Require `J` to be a two-sided ideal of exactly `codomain(f)`.
"""
function preimage(f::AssociativeAlgebraOrderMap,
                  J::AssociativeAlgebraOrderIdeal)
  @req base_ring(J) === codomain(f) "The ideal belongs to a different order"
  @req is_left_ideal(J) && is_right_ideal(J) "The ideal must be two-sided"
  O = domain(f)
  M = preimage(f.data, J)::typeof(underlying_module(O))
  L = lattice(algebra(O), base_ring(O), M)
  return ideal(O, L; side = :twosided, check = false)
end

@doc raw"""
    preimage(f::AssociativeAlgebraOrderMap, J::AbsAlgAssIdl)

Return the integral two-sided ideal of `domain(f)` mapping into `J`.
Require `J` to be a two-sided ideal of exactly `codomain(f)`.
Supported for residue projections.
"""
function preimage(f::AssociativeAlgebraOrderMap, J::AbsAlgAssIdl)
  @req algebra(J) === codomain(f) "The ideal belongs to a different algebra"
  @req is_left_ideal(J) && is_right_ideal(J) "The ideal must be two-sided"
  O = domain(f)
  M = preimage(f.data, J)::typeof(underlying_module(O))
  L = lattice(algebra(O), base_ring(O), M)
  return ideal(O, L; side = :twosided, check = false)
end

is_injective(f::AssociativeAlgebraOrderMap) = is_injective(_module_map(f.data))::Bool
is_surjective(f::AssociativeAlgebraOrderMap) = is_surjective(_module_map(f.data))::Bool
is_bijective(f::AssociativeAlgebraOrderMap) = is_bijective(_module_map(f.data))::Bool

function Hecke.id_hom(O::AssociativeAlgebraOrder)
  return inclusion_map(O, O)
end

function inclusion_map(O::AssociativeAlgebraOrder,
                        C::AssociativeAlgebraOrder)
  @req algebra(O) === algebra(C) "The orders have different ambient algebras"
  q = EmbeddedModules.inclusion_map(underlying_module(O), underlying_module(C))
  return _hom(O, _OrderToOrderMapData(q, C); check = false)
end

function Hecke.AbstractAlgebra.show_map_head(io::IO,
                                           f::AssociativeAlgebraOrderMap)
  print(io, "Homomorphism from an associative algebra order")
end
