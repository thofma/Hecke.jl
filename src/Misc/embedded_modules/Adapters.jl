underlying_module(O::Union{Hecke.NumFieldOrder, GenOrd}) =
  underlying_module(O, base_ring(O))

function underlying_module(O::Union{Hecke.NumFieldOrder, GenOrd}, R::Ring)
  @req base_ring(O) === R "The order has a different coefficient ring"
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

_basis_inverse(O) = Hecke.basis_matrix_inverse(O)

function _basis_inverse(O::Hecke.RelNumFieldOrder)
  K = Hecke.base_field(Hecke.field(O))
  return Hecke.basis_mat_inv(O; copy = false)::dense_matrix_type(K)
end

function _underlying_module(O, R, K::Ring)
  F = Hecke.field(O)
  @req Hecke.base_field(F) === K "The coordinate field does not agree with the field model"
  return get_attribute!(O, :embedded_module_adapter) do
    if _ring_type(R) === _PID
      return embedded_module(R, K, _basis_data(O);
        overstructure = F, is_basis_matrix = true,
        inverse = deepcopy(_basis_inverse(O)))
    end
    # A native pseudo-basis need not be in the module backend's normal form.
    return embedded_module(R, K, _basis_data(O);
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
  M = embedded_module(R, overring(N), _basis_data(I))
  # Native ideal presentations use the order basis as their coordinates.
  return linear_image(M, matrix(_basis_data(O));
                      overstructure = Hecke.field(O))::typeof(N)
end

_basis_data(I::Union{Hecke.AbsNumFieldOrderIdeal,
                    Hecke.AbsNumFieldOrderFractionalIdeal,
                    Hecke.GenOrdIdl, Hecke.GenOrdFracIdl}) =
  Hecke.basis_matrix(I)

_basis_data(I::Union{Hecke.RelNumFieldOrderIdeal,
                    Hecke.RelNumFieldOrderFractionalIdeal}) = basis_pmatrix(I)

function _presentation_in_order(O, M::EmbeddedModule)
  N = linear_image(M, _basis_inverse(O))
  return _basis_data(N)
end

elem_in_module(x::Union{Hecke.NumFieldOrderElem, Hecke.GenOrdElem}) =
  elem_in_module(x, base_ring(parent(x)))

function elem_in_module(x::Union{Hecke.NumFieldOrderElem, Hecke.GenOrdElem},
                        R::Ring)
  M = underlying_module(parent(x), R)
  c = Hecke.coordinates(Hecke.field(parent(x))(x))
  return _element_from_ambient_coordinates(M, c; check = false)
end

function _field_element(F::Hecke.Field, x::EmbeddedModuleElem)
  @req overstructure(parent(x)) === F "The module has a different ambient field"
  return F(ambient_coordinates(x))
end

function elem_in_field(x::EmbeddedModuleElem)
  F = overstructure(parent(x))
  @req F isa Hecke.Field "The module must have an ambient field"
  return _field_element(F, x)
end

function _order_element(O::Hecke.NumFieldOrder, x::EmbeddedModuleElem;
                        check::Bool = true)
  return O(_field_element(Hecke.field(O), x), check)
end

function _order_element(O::GenOrd, x::EmbeddedModuleElem; check::Bool = true)
  return O(_field_element(Hecke.field(O), x); check)
end

function _check_ideal_module(O, M::EmbeddedModule;
                             integral::Bool, check::Bool)
  N = underlying_module(O, ring(M))
  _check_compatible(M, N)
  check || return nothing
  @req !integral || issubset(M, N) "The module is not contained in the order"
  iszero(rank(M)) && return nothing
  F = Hecke.field(O)
  product = (a, b) -> Hecke.coordinates(F(a)*F(b))
  P = bilinear_image(N, M, product, ambient_rank(M); overstructure = F)
  @req issubset(P, M) "The module is not stable under the order"
  return nothing
end

function _build_fractional_ideal(O, M::EmbeddedModule)
  iszero(rank(M)) && return Hecke.fractional_ideal(ideal(O, zero(O)))
  return Hecke.fractional_ideal(O, _presentation_in_order(O, M))
end

function _ideal_from_module(O::Union{Hecke.NumFieldOrder, GenOrd},
                            M::EmbeddedModule; check::Bool = true)
  _check_ideal_module(O, M; integral = true, check)
  J = _build_fractional_ideal(O, M)
  # Containment in O makes the normalized denominator a unit.
  return Hecke.numerator(Hecke.simplify(J))::Hecke.ideal_type(typeof(O))
end

function _fractional_ideal_from_module(
    O::Union{Hecke.NumFieldOrder, GenOrd}, M::EmbeddedModule;
    check::Bool = true)
  _check_ideal_module(O, M; integral = false, check)
  return _build_fractional_ideal(O, M)::Hecke.fractional_ideal_type(typeof(O))
end
