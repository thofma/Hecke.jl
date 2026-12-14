@attributes mutable struct AssociativeAlgebraOrder{BaseRingType, RingKind <: _RingType, AlgType} <: NCRing
  algebra::AlgType
  lattice::AssociativeAlgebraLattice{BaseRingType, AlgType}

  function AssociativeAlgebraOrder(L::AssociativeAlgebraLattice{R, A};
                                  check::Bool = true) where {R <: Ring, A <: AbstractAssociativeAlgebra}
    @req !check || defines_order(L) "The lattice does not define an order"
    return new{R, _ring_type(R), A}(algebra(L), L)
  end
end

struct _GenericOrderMapData{Q <: EmbeddedModuleMap}
  q::Q
end

struct _OrderToOrderMapData{Q <: EmbeddedModuleMap, C <: NCRing}
  q::Q
  target::C

  function _OrderToOrderMapData(q::Q, C::T) where
      {Q <: EmbeddedModuleMap, T <: NCRing}
    R = EmbeddedModules.ring(codomain(q))
    @req codomain(q) === underlying_module(C, R) "The map has the wrong target module"
    return new{Q, T}(q, C)
  end
end

@doc raw"""
    OrderProductDecomposition

A product decomposition of a maximal commutative order `O` into native
maximal orders, with unital component projections. Elements and integral
ideals are uniquely determined by their component images.
"""
struct OrderProductDecomposition{O, A, C, P}
  order::O
  algebra_decomposition::A
  components::Vector{C}
  projections::Vector{P}
end

struct _OrderReductionMapData{Q <: EmbeddedModuleMap, B <: StructureConstantAlgebra}
  q::Q
  target::B
end

struct AssociativeAlgebraOrderQuotient{I, M, V} <: NCRing
  ideal::I
  projection::EmbeddedModuleMap{M, V}
end

struct AssociativeAlgebraOrderQuotientElem{Q, E} <: NCRingElem
  parent::Q
  elem::E
end

struct _OrderQuotientMapData{Q <: AssociativeAlgebraOrderQuotient}
  target::Q
end

const _OrderMapData =
  Union{_GenericOrderMapData, _OrderToOrderMapData, _OrderReductionMapData,
        _OrderQuotientMapData}

struct AssociativeAlgebraOrderMap{D <: AssociativeAlgebraOrder,
                                C <: NCRing} <:
       Map{D, C, HeckeMap, AssociativeAlgebraOrderMap}
  domain::D
  codomain::C
  data::_OrderMapData
end

mutable struct AssociativeAlgebraOrderElem{OrderType, LatticeElemType} <: NCRingElem
  parent::OrderType
  elem_in_lattice::LatticeElemType

  function AssociativeAlgebraOrderElem(O::AssociativeAlgebraOrder,
                                      x::AssociativeAlgebraLatticeElem)
    @req parent(x) === underlying_lattice(O) "The element belongs to a different lattice"
    return new{typeof(O), typeof(x)}(O, x)
  end
end

@attributes mutable struct AssociativeAlgebraOrderIdeal{
    OrderType <: AssociativeAlgebraOrder,
    AlgType <: AbstractAssociativeAlgebra}
  lattice::AssociativeAlgebraLattice{OrderType, AlgType}

  # With check = false, the caller has established containment and stability.
  function AssociativeAlgebraOrderIdeal(O::AssociativeAlgebraOrder,
                                       M::EmbeddedModule;
                                       side::Symbol, check::Bool = true)
    A = algebra(O)
    @req !check || issubset(M, underlying_module(O)) "The module is not contained in the order"
    L = AssociativeAlgebraLattice(A, O, M; side, check)
    return new{typeof(O), typeof(A)}(L)
  end

  function AssociativeAlgebraOrderIdeal(O::AssociativeAlgebraOrder,
                                       L::AssociativeAlgebraLattice;
                                       side::Symbol, check::Bool = true)
    _check_ideal_side(side)
    @req ambient_space(L) === algebra(O) "The order and lattice have different ambient algebras"
    @req coefficient_ring(L) === base_ring(O) "The coefficient rings do not agree"
    @req base_ring(L) === base_ring(O) || base_ring(L) === O "The lattice has a different acting order"
    @req issubset(underlying_module(L), underlying_module(O)) "The lattice is not contained in the order"
    N = lattice(algebra(O), O, L; side, check)
    return new{typeof(O), typeof(algebra(O))}(N)
  end
end
