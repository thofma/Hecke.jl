@attributes mutable struct AssociativeAlgebraLattice{RingType, AmbientType}
  base_ring::RingType
  ambient::AmbientType
  M::EmbeddedModule
  side::Symbol
  basis::Vector

  function AssociativeAlgebraLattice(V::AmbientType, S::RingType,
                                     M::EmbeddedModule;
                                     side::Symbol = :scalar,
                                     check::Bool = true) where {RingType, AmbientType}
    @req V isa Union{AbstractAssociativeAlgebra, ModAlgAss} "Invalid ambient object"
    @req S isa Union{Ring, AssociativeAlgebraOrder} "Invalid acting ring"
    R = _lattice_coefficient_ring(S)
    @req ring(M) === R "Coefficient rings do not agree"
    @req overring(M) === _lattice_field(V) "Scalar fields do not agree"
    @req overstructure(M) === V "Ambient objects do not agree"
    @req ambient_rank(M) == dim(V) "The module has the wrong ambient rank"
    if S === R
      @req side === :scalar "Coefficient lattices have scalar action"
    else
      @req side in (:left, :right, :twosided) "Invalid lattice action"
      @req !(V isa ModAlgAss) || side === :right "Modules have right action"
      @req (V isa ModAlgAss ? algebra(V) : V) === algebra(S) "Algebras do not agree"
    end
    L = new{RingType, AmbientType}(S, V, M, side)
    if check && S !== R
      @req _defines_lattice(L, side) "The coefficient lattice is not invariant under the order"
    end
    return L
  end
end

struct AssociativeAlgebraLatticeMap{D <: AssociativeAlgebraLattice,
                                   C,
                                   F <: EmbeddedModuleMap} <:
       Map{D, C, HeckeMap, AssociativeAlgebraLatticeMap}
  domain::D
  codomain::C
  underlying_map::F

  function AssociativeAlgebraLatticeMap(L::AssociativeAlgebraLattice,
                                       N,
                                       f::EmbeddedModuleMap; check::Bool = true)
    @req domain(f) === underlying_module(L) "The map has the wrong domain module"
    @req codomain(f) === N "The map has the wrong codomain"
    @req !check || base_ring(L) === coefficient_ring(L) "Use coefficient_lattice for coefficient-linear maps"
    return new{typeof(L), typeof(N), typeof(f)}(L, N, f)
  end

  function AssociativeAlgebraLatticeMap(L::AssociativeAlgebraLattice,
                                       N::AssociativeAlgebraLattice,
                                       f::EmbeddedModuleMap; check::Bool = true)
    @req base_ring(L) === base_ring(N) "The lattices must have the same acting ring"
    @req L.side === N.side "The lattices must have the same action"
    @req domain(f) === underlying_module(L) "The map has the wrong domain module"
    @req codomain(f) === underlying_module(N) "The map has the wrong codomain module"
    check && _check_lattice_map_action(L, N, f)
    return new{typeof(L), typeof(N), typeof(f)}(L, N, f)
  end
end

mutable struct AssociativeAlgebraLatticeElem{LatticeType, ModuleElemType, AmbientElemType}
  parent::LatticeType
  elem_in_module::ModuleElemType
  elem_in_ambient::AmbientElemType

  function AssociativeAlgebraLatticeElem(L::AssociativeAlgebraLattice, m::EmbeddedModuleElem)
    @req parent(m) === underlying_module(L) "The element belongs to a different embedded module"
    return new{typeof(L), typeof(m), elem_type(ambient_space(L))}(L, m)
  end

  function AssociativeAlgebraLatticeElem(L::AssociativeAlgebraLattice,
                                       m::EmbeddedModuleElem,
                                       a::Union{AbstractAssociativeAlgebraElem, ModAlgAssElem})
    @req parent(m) === underlying_module(L) "The element belongs to a different embedded module"
    @req parent(a) === ambient_space(L) "The element belongs to a different ambient object"
    return new{typeof(L), typeof(m), elem_type(ambient_space(L))}(L, m, a)
  end
end
