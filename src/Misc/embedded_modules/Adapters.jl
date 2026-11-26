underlying_module(O::Union{Hecke.NumFieldOrder, GenOrd}) =
  underlying_module(O, base_ring(O))

function underlying_module(O::Union{Hecke.NumFieldOrder, GenOrd}, R::Ring)
  return _underlying_module(O, R, _ring_type(R))
end

_underlying_module(O, R, ::Type{_PID}) =
  _underlying_module(O, R, Hecke.base_field(Hecke.field(O)))

function _underlying_module(O, R, ::Type{_DD})
  @req Hecke.is_maximal(R) "The coefficient order must be maximal"
  return _underlying_module(O, R, Hecke.field(R))
end

_basis_data(O::Hecke.AbsNumFieldOrder) = Hecke.basis_matrix(O)
_basis_data(O::Hecke.RelNumFieldOrder) = basis_pmatrix(O)
_basis_data(O::GenOrd) = deepcopy(Hecke.basis_matrix(O))

_basis_data(B::MatElem, R::Ring) = B

function _basis_data(P::PMat, R::Ring)
  K = Hecke.field(R)
  # Equivalent maximal coefficient orders can have distinct representations.
  # Transport their ideals through the common native field, retaining R.
  C = Hecke.fractional_ideal_type(R)[
    Hecke.order(I) === R ? deepcopy(I) :
    Hecke.fractional_ideal(R,
      elem_type(K)[K(x) for x in _coefficient_ideal_generators(I)])
    for I in Hecke.coefficient_ideals(P)]
  return Hecke.pseudo_matrix(R, matrix(P), C)
end

function _underlying_module(O, R, K::Ring)
  F = Hecke.field(O)
  if O !== R
    S = F === K ? O : base_ring(O)
    if S !== R
      @req Hecke.field(S) === K && Hecke.field(R) === K "The coefficient fields do not agree"
      @req base_ring(S) === base_ring(R) "The coefficient orders have different base rings"
      @req Hecke.is_maximal(S) && Hecke.is_maximal(R) "The coefficient orders must be maximal"
    end
    @req F === K || Hecke.base_field(F) === K "The coordinate field does not agree with the field model"
  end
  cache = get_attribute!(O, :embedded_module_adapters) do
    IdDict{Any, Any}()
  end
  return get!(cache, R) do
    if F === K
      return embedded_module(R, K, Hecke.identity_matrix(K, 1);
                             overstructure = F, is_basis_matrix = true)
    end
    if _ring_type(R) === _PID
      return embedded_module(R, K, _basis_data(O);
        overstructure = F, is_basis_matrix = true,
        inverse = deepcopy(Hecke.basis_matrix_inverse(O)))
    end
    # A native pseudo-basis need not be in the module backend's normal form.
    return embedded_module(R, K, _basis_data(_basis_data(O), R);
                           overstructure = F)
  end::_embedded_module_type(typeof(R), typeof(K))
end

underlying_module(I::Union{Hecke.NumFieldOrderIdeal,
                           Hecke.NumFieldOrderFractionalIdeal,
                           Hecke.GenOrdIdl, Hecke.GenOrdFracIdl}) =
  underlying_module(I, base_ring(Hecke.order(I)))

function underlying_module(I::Union{Hecke.NumFieldOrderIdeal,
                                    Hecke.NumFieldOrderFractionalIdeal,
                                    Hecke.GenOrdIdl, Hecke.GenOrdFracIdl},
                           R::Ring)
  O = Hecke.order(I)
  N = underlying_module(O, R)
  iszero(I) && return _zero_module_like(N)
  if Hecke.field(O) === overring(N)
    if O === R
      return deepcopy(I)*N
    end
    # The two maximal coefficient orders describe the same subring of K.
    K = overring(N)
    J = Hecke.fractional_ideal(R, elem_type(K)[K(x) for x in basis(I)])
    return J*N
  end
  return embedded_module(R, overring(N), _basis_data(_basis_data(I), R);
                         overstructure = Hecke.field(O))::typeof(N)
end

function _basis_data(I::Union{Hecke.AbsNumFieldOrderIdeal,
                             Hecke.AbsNumFieldOrderFractionalIdeal,
                             Hecke.GenOrdIdl, Hecke.GenOrdFracIdl})
  O = Hecke.order(I)
  K = Hecke.base_field(Hecke.field(O))
  # Native ideal matrices refer to the order basis, not the field basis.
  return change_base_ring(K, Hecke.basis_matrix(I))*_basis_data(O)
end

function _basis_data(I::Union{Hecke.RelNumFieldOrderIdeal,
                             Hecke.RelNumFieldOrderFractionalIdeal})
  P = basis_pmatrix(I)
  return Hecke.pseudo_matrix(matrix(P)*matrix(_basis_data(Hecke.order(I))),
                             Hecke.coefficient_ideals(P))
end

elem_in_module(x::Union{Hecke.NumFieldOrderElem, Hecke.GenOrdElem}) =
  elem_in_module(x, base_ring(parent(x)))

function elem_in_module(x::Union{Hecke.NumFieldOrderElem, Hecke.GenOrdElem},
                        R::Ring)
  M = underlying_module(parent(x), R)
  F = Hecke.field(parent(x))
  a = F(x)
  c = F === overring(M) ? [a] : Hecke.coordinates(a)
  return _element_from_ambient_coordinates(M, c; check = false)
end

function elem_in_field(x::EmbeddedModuleElem)
  M = parent(x)
  F = overstructure(M)
  @req F isa Hecke.Field "The module must have an ambient field"
  c = ambient_coordinates(x)
  return F === overring(M) ? only(c) : F(c)
end

function _order_element(O::Hecke.NumFieldOrder, x::EmbeddedModuleElem;
                        check::Bool = true)
  @req overstructure(parent(x)) === Hecke.field(O) "The module has a different ambient field"
  return O(elem_in_field(x), check)
end

function _order_element(O::GenOrd, x::EmbeddedModuleElem; check::Bool = true)
  @req overstructure(parent(x)) === Hecke.field(O) "The module has a different ambient field"
  return O(elem_in_field(x); check)
end

function _ideal_from_module(O::Union{Hecke.NumFieldOrder, GenOrd},
                            M::EmbeddedModule; check::Bool = true)
  if O === ring(M)
    @req ambient_rank(M) == 1 "The module must have ambient rank one"
    iszero(rank(M)) && return ideal(O, zero(O))::Hecke.ideal_type(typeof(O))
    return _ideal_from_module(M)::Hecke.ideal_type(typeof(O))
  end
  N = underlying_module(O, ring(M))
  _check_compatible(M, N)
  @req !check || issubset(M, N) "The module is not contained in the order"
  I = ideal(O, zero(O))
  for x in _assignment_generators(M)
    I += ideal(O, O(elem_in_field(x)))
  end
  @req !check || underlying_module(I, ring(M)) == M "The module is not stable under the order"
  return I::Hecke.ideal_type(typeof(O))
end

function _fractional_ideal_from_module(
    O::Union{Hecke.NumFieldOrder, GenOrd}, M::EmbeddedModule;
    check::Bool = true)
  N = underlying_module(O, ring(M))
  _check_compatible(M, N)
  iszero(rank(M)) && return Hecke.fractional_ideal(ideal(O, zero(O)))
  F = Hecke.field(O)
  xs = elem_type(F)[elem_in_field(x) for x in _assignment_generators(M)]
  I = Hecke.fractional_ideal(Hecke.fractional_ideal(O, xs))
  @req !check || underlying_module(I, ring(M)) == M "The module is not stable under the order"
  return I::Hecke.fractional_ideal_type(typeof(O))
end
