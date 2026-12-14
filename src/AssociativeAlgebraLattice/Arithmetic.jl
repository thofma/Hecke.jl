################################################################################
#
#  Arithmetic
#
################################################################################

function +(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  _check_compatible(L, M)
  return _lattice_like(L, underlying_module(L) + underlying_module(M))
end

function intersect(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  _check_compatible(L, M)
  return _lattice_like(L, intersect(underlying_module(L), underlying_module(M)))
end

@doc raw"""
    is_subset_locally(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice, p)

Return whether `L` localized at `p` is contained in `M` localized at `p`.
Require compatible lattices.
"""
function is_subset_locally(L::AssociativeAlgebraLattice,
                            M::AssociativeAlgebraLattice, p)
  _check_compatible(L, M)
  return is_subset_locally(underlying_module(L), underlying_module(M), p)
end

@doc raw"""
    is_equal_locally(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice, p)

Return whether compatible lattices `L` and `M` have equal localizations at `p`.
"""
function is_equal_locally(L::AssociativeAlgebraLattice,
                           M::AssociativeAlgebraLattice, p)
  _check_compatible(L, M)
  return is_equal_locally(underlying_module(L), underlying_module(M), p)
end

@doc raw"""
    lattice_with_local_conditions(L::AssociativeAlgebraLattice, primes, lattices)

Return the lattice with localization `lattices[i]` at `primes[i]` and the
same localizations as `L` elsewhere. Require compatible lattices with the
same fraction-field span and distinct primes. Preserve the action of `L`.
"""
function lattice_with_local_conditions(L::AssociativeAlgebraLattice,
                                        primes, lattices::AbstractVector)
  for M in lattices
    _check_compatible(L, M)
  end
  N = lattice_with_local_conditions(underlying_module(L), primes,
                                    underlying_module.(lattices))
  return _lattice_like(L, N)
end

function *(L::AssociativeAlgebraLattice, M::AssociativeAlgebraLattice)
  _check_compatible(L, M)
  @req ambient_space(L) isa AbstractAssociativeAlgebra "Lattice products require an algebra ambient"
  A = algebra(L)
  product = (x, y) -> coefficients(A(x)*A(y); copy = false)
  N = EmbeddedModules.bilinear_image(underlying_module(L),
        underlying_module(M), product, dim(A); overstructure = A)
  return _lattice_like(L, N)
end

function _multiply(L::AssociativeAlgebraLattice,
                   x::AbstractAssociativeAlgebraElem, side::Symbol)
  A = _ambient_action(ambient_space(L), x, side)
  M = EmbeddedModules.linear_image(underlying_module(L), A;
                                   overstructure = ambient_space(L))
  return lattice(ambient_space(L), coefficient_ring(L), M)
end

function *(x::AbstractAssociativeAlgebraElem, L::AssociativeAlgebraLattice)
  @req parent(x) === algebra(L) "The element and lattice have different ambient algebras"
  @req ambient_space(L) isa AbstractAssociativeAlgebra "Modules only have right action"
  N = _multiply(L, x, :left)
  return L.side in (:right, :twosided) ? _lattice_like(L, underlying_module(N); side = :right) : N
end

function *(L::AssociativeAlgebraLattice, x::AbstractAssociativeAlgebraElem)
  @req parent(x) === algebra(L) "The element and lattice have different ambient algebras"
  N = _multiply(L, x, :right)
  return L.side in (:left, :twosided) ? _lattice_like(L, underlying_module(N); side = :left) : N
end

function _scale_lattice(x, L::AssociativeAlgebraLattice)
  if iszero(x)
    return _lattice_like(L, EmbeddedModules._zero_module_like(underlying_module(L)))
  end
  return _lattice_like(L, x*underlying_module(L))
end

function *(x::IntegerUnion, L::AssociativeAlgebraLattice)
  return _scale_lattice(base_field(L)(x), L)
end

function *(x::RingElem, L::AssociativeAlgebraLattice)
  R = coefficient_ring(L)
  K = base_field(L)
  @req parent(x) === R || parent(x) === K "The scalar does not belong to the coefficient ring or its fraction field"
  y = parent(x) === R ? image(fraction_map(underlying_module(L)), x) : x
  return _scale_lattice(y, L)
end

*(L::AssociativeAlgebraLattice, x::Union{IntegerUnion, RingElem}) = x*L

@doc raw"""
    _order_span(L::AssociativeAlgebraLattice, O::NCRing, side::Symbol)

Return the coefficient lattice `O*L`, `L*O`, or `O*L*O` for `side` equal to
`:left`, `:right`, or `:twosided`, respectively. It is the smallest lattice
containing `L` that is stable under the requested action of `O`.
Module ambients support only `:right`.
"""
function _order_span(L::AssociativeAlgebraLattice, O::NCRing, side::Symbol)
  if side === :twosided
    return _order_span(_order_span(L, O, :left), O, :right)
  end
  V, A = ambient_space(L), algebra(O)
  product = (o, v) -> v*_ambient_action(V, A(o), side)
  # The backend includes the coefficient ideals of both input modules.
  M = EmbeddedModules.bilinear_image(underlying_module(O),
        underlying_module(L), product, dim(V); overstructure = V)
  return lattice(V, coefficient_ring(L), M)
end

function _defines_lattice(L::AssociativeAlgebraLattice, side::Symbol)
  C = coefficient_lattice(L)
  return issubset(underlying_module(_order_span(C, base_ring(L), side)),
                   underlying_module(L))
end

function is_left_ideal(L::AssociativeAlgebraLattice)
  @req ambient_space(L) isa AbstractAssociativeAlgebra "The ambient object must be an algebra"
  @req base_ring(L) !== coefficient_ring(L) "The lattice has no acting order"
  return get_attribute!(L, :is_left_ideal) do
    L.side in (:left, :twosided) || _defines_lattice(L, :left)
  end::Bool
end

function is_right_ideal(L::AssociativeAlgebraLattice)
  @req base_ring(L) !== coefficient_ring(L) "The lattice has no acting order"
  return get_attribute!(L, :is_right_ideal) do
    L.side in (:right, :twosided) || _defines_lattice(L, :right)
  end::Bool
end

# Action matrices act on ambient row coordinates from the right:
# coefficients(x) * representation_matrix(o, :left) == coefficients(o*x)
# coefficients(x) * representation_matrix(o, :right) == coefficients(x*o)
_ambient_action(A::AbstractAssociativeAlgebra, x, side::Symbol) =
  representation_matrix(x, side)

function _ambient_action(V::ModAlgAss, x, side::Symbol)
  @req side === :right "Modules have right action"
  return action(V, x)
end

@doc raw"""
    action(L::AssociativeAlgebraLattice, x; side = L.side)

Return the matrix of the action of an element of the acting order on the
coefficient basis or pseudo-basis of `L`, using row coordinates. The entries
lie in the fraction field; for a pseudo-basis they must respect its coefficient
ideals. For two-sided lattices specify `:left` or `:right`.
"""
function action(L::AssociativeAlgebraLattice, x; side::Symbol = L.side)
  @req side in (:left, :right) "Specify a left or right action"
  @req L.side === side || L.side === :twosided "The lattice does not have this action"
  @req parent(x) === base_ring(L) "The element has a different acting order"
  a = elem_in_algebra(x)
  M = underlying_module(L)
  f = EmbeddedModules._hom_from_ambient_matrix(M, M,
        _ambient_action(ambient_space(L), a, side))
  return change_base_ring(base_field(L), matrix(EmbeddedModules.data(f)))
end

function action_of_basis(L::AssociativeAlgebraLattice)
  @req base_ring(L) !== coefficient_ring(L) "The lattice has no acting order"
  @req _ring_type(coefficient_ring(L)) === _PID "Use the order pseudo-basis for Dedekind coefficients"
  return [action(L, x) for x in basis(base_ring(L))]
end
