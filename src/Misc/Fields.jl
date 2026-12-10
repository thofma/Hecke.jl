@doc raw"""
    FieldExtensionContext(L, K)
    FieldExtensionContext(f)

View the field `L` as a vector space over `K` using the native embedding
or the supplied embedding `f: K -> L`. For number fields, the native
embedding follows the chain of base fields. Use `basis` for the relative
basis, `image` for coordinates over `K`, and `preimage` to reconstruct in `L`.
"""
mutable struct FieldExtensionContext{R, S, T, U, V}
  L::R
  K::S
  f::T
  M::U
  B::V
  isone::Bool

  function FieldExtensionContext(L::R, K::S, f::T, B::V,
                                 M::U) where {R, S, T, U, V}
    return new{R, S, T, U, V}(L, K, f, M, B, isone(M))
  end
end

const FldToVecMor = FieldExtensionContext

function FieldExtensionContext(L, K, f, B)
  return FieldExtensionContext(L, K, f, B, identity_matrix(K, length(B)))
end

function FieldExtensionContext(L::Field, K::Field)
  @req L === K && !(L isa FinField) "No native inclusion for these fields"
  return FieldExtensionContext(L, K, identity, [one(L)])
end

function FieldExtensionContext(L::NumField, K::QQField)
  return FieldExtensionContext(L, K, identity, absolute_basis(L))
end

function FieldExtensionContext(L::NumField, K::NumField)
  if L === K
    return FieldExtensionContext(L, K, identity, [one(L)])
  end
  E = base_field(L)
  if E === K
    return FieldExtensionContext(L, K, identity, basis(L))
  end
  @req E isa NumField "The field must occur in the base-field tower"
  f = hom(E, L)
  while E !== K
    F = base_field(E)
    @req F isa NumField "The field must occur in the base-field tower"
    f = compose(hom(F, E), f)
    E = F
  end
  return FieldExtensionContext(f)
end

function FieldExtensionContext(L::Generic.AbsSimpleFunctionField,
                               K::Generic.RationalFunctionField)
  @req K === base_field(L) "The field must be the underlying rational function field"
  return FieldExtensionContext(L, K, identity, basis(L))
end

function FieldExtensionContext(L, f::NumFieldHom)
  @req L === codomain(f) "The field must be the codomain of the embedding"
  return FieldExtensionContext(f)
end

function FieldExtensionContext(
    f::NumFieldHom{<:Union{QQField, NumField}, <:NumField})
  K, L = domain(f), codomain(f)
  n, m = absolute_degree(L), absolute_degree(K)
  d = divexact(n, m)
  B = d == 1 ? [one(L)] : powers(absolute_primitive_element(L), d - 1)
  BK = absolute_basis(K)
  embedded_basis = map(f, BK)
  # Each block of m products corresponds to one relative basis element.
  A = matrix(QQ, [absolute_coordinates(b*a) for b in B for a in embedded_basis])
  regroup = zero_matrix(K, n, d)
  for i in 1:d, j in 1:m
    regroup[(i - 1)*m + j, i] = BK[j]
  end
  M = change_base_ring(K, inv(A)) * regroup
  return FieldExtensionContext(L, K, f, B, M)
end

const _NemoAbsoluteFiniteField =
  Union{fpField, FpField, fqPolyRepField, FqPolyRepField, FqField}

function FieldExtensionContext(L::T, K::T) where {T <: _NemoAbsoluteFiniteField}
  @req characteristic(K) == characteristic(L) "The field characteristics differ"
  if L isa FqField
    @req is_absolute(L) && is_absolute(K) "The fields must be absolute"
  end
  f = Nemo.embed(K, L)
  if L === K
    return FieldExtensionContext(L, K, f, [one(L)])
  end
  return FieldExtensionContext(f)
end

function FieldExtensionContext(L::Union{fqPolyRepField, FqPolyRepField},
                               K::Union{fpField, FpField})
  # Nemo embeds these prime fields via native scalar arithmetic.
  @req (L isa fqPolyRepField) == (K isa fpField) "Incompatible field types"
  @req characteristic(K) == characteristic(L) "The field characteristics differ"
  return FieldExtensionContext(L, K, identity, absolute_basis(L))
end

function FieldExtensionContext(
    f::Nemo.FinFieldMorphism{<:_NemoAbsoluteFiniteField, <:_NemoAbsoluteFiniteField})
  K, L = domain(f), codomain(f)
  @req !(L isa FqField) || is_absolute(L) "The codomain must be absolute"
  @req !(K isa FqField) || is_absolute(K) "The domain must be absolute"
  @req characteristic(K) == characteristic(L) "The field characteristics differ"
  m = absolute_degree(K)
  d = divexact(absolute_degree(L), m)
  # An absolute generator also generates L over the image of K.
  B = absolute_basis(L)[1:d]
  if m == 1
    return FieldExtensionContext(L, K, f, B)
  end
  embedded_basis = map(f, absolute_basis(K))
  A = matrix([absolute_coordinates(b*a) for b in B for a in embedded_basis])
  return FieldExtensionContext(L, K, f, B, inv(A))
end

basis(f::FieldExtensionContext) = f.B

function image(f::FieldExtensionContext, a)
  @req parent(a) === f.L "The element belongs to a different field"
  if f.L === f.K && f.isone
    return [a]
  end
  return _field_coordinates(f, a)
end

function _field_coordinates(
    ::FieldExtensionContext{<:NumField, QQField, typeof(identity)}, a)
  return absolute_coordinates(a)
end

function _field_coordinates(
    ::FieldExtensionContext{<:NumField, <:NumField, typeof(identity)}, a)
  return coordinates(a)
end

function _field_coordinates(
    ::FieldExtensionContext{<:Generic.AbsSimpleFunctionField}, a)
  return coordinates(a)
end

function _field_coordinates(
    f::FieldExtensionContext{<:NumField, <:Field, <:NumFieldHom}, a)
  c = absolute_coordinates(a)
  v = matrix(f.K, 1, length(c), c) * f.M
  return elem_type(f.K)[v[1, i] for i in 1:ncols(v)]
end

function _field_coordinates(
    f::FieldExtensionContext{<:_NemoAbsoluteFiniteField}, a)
  K = f.K
  c = absolute_coordinates(a)
  m = absolute_degree(K)
  if m == 1
    return [K(lift(ZZ, x)) for x in c]
  end
  v = matrix(base_ring(f.M), 1, length(c), c) * f.M
  BK = absolute_basis(K)
  return [sum(K(lift(ZZ, v[1, (i - 1)*m + j])) * BK[j] for j in 1:m)
          for i in eachindex(f.B)]
end

function preimage(f::FieldExtensionContext, v::Vector)
  @req length(v) == length(f.B) "The coordinate vector has the wrong length"
  @req all(c -> parent(c) === f.K, v) "The coordinates have the wrong parent"
  return dot(f.B, map(f.f, v))::elem_type(f.L)
end
