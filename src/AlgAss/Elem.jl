################################################################################
#
#  Parent
#
################################################################################

_is_sparse(a::AbstractAssociativeAlgebraElem) = _is_sparse(parent(a))

_is_dense(a::AbstractAssociativeAlgebraElem) = _is_dense(parent(a))

# The field is untyped, since dense elements leave it undefined.
_coeffs_sparse(a::AbstractAssociativeAlgebraElem{T}) where {T} =
  a.coeffs_sparse::sparse_row_type(T)

function AbstractAlgebra.promote_rule(U::Type{<:AbstractAssociativeAlgebraElem}, ::Type{S}) where {S}
  T = elem_type(base_ring_type(parent_type(U)))
  if AbstractAlgebra.promote_rule(T, S) === T
    return U
  else
    return Union{}
  end
end

function AbstractAlgebra.promote_rule(::Type{S}, ::Type{S}) where {S <: AbstractAssociativeAlgebraElem}
  return S
end

parent_type(::Type{AssociativeAlgebraElem{T, S}}) where {T, S} = S

parent_type(::Type{GroupAlgebraElem{T, S}}) where {T, S} = S

parent(a::AbstractAssociativeAlgebraElem) = a.parent

is_exact_type(::Type{<:AbstractAssociativeAlgebraElem{T}}) where {T} = is_exact_type(T)

function (K::AbsSimpleNumField)(a::AbstractAssociativeAlgebraElem{AbsSimpleNumFieldElem})
  @assert K == base_ring(parent(a))
  @assert has_one(parent(a))
  o = one(parent(a))

  if iszero(a)
    return zero(K)
  end

  i = findfirst(!iszero, o.coeffs)

  fl, c = divides(a.coeffs[i], o.coeffs[i])

  if fl
    if c * o == a
      return c
    end
  end

  error("Not an element of the base field")
end

function (K::QQField)(a::AbstractAssociativeAlgebraElem{QQFieldElem})
  @assert K == base_ring(parent(a))
  @assert has_one(parent(a))
  o = one(parent(a))

  if iszero(a)
    return zero(K)
  end

  i = findfirst(!iszero, o.coeffs)

  fl, c = divides(a.coeffs[i], o.coeffs[i])

  if fl
    if c * o == a
      return c
    end
  end

  error("Not an element of the base field")
end


################################################################################
#
#  elem_in_algebra
#
################################################################################

# This is may look weird but is really useful.
function _elem_in_algebra(a::AbstractAssociativeAlgebraElem; copy::Bool = true)
  if copy
    return deepcopy(a)
  else
    return a
  end
end

################################################################################
#
#  Special elements
#
################################################################################

zero(A::AbstractAssociativeAlgebra) = A()::elem_type(A)

function one(A::AbstractAssociativeAlgebra)
  if !has_one(A)
    error("Algebra does not have a one")
  end
  if _is_dense(A)
    return A(deepcopy(A.one)) # deepcopy needed by mul!
  else
    return A(deepcopy(A.sparse_one)::sparse_row_type(base_ring(A)))
  end
end

################################################################################
#
#  Is integral
#
################################################################################

@doc raw"""
    is_integral(a::AbstractAssociativeAlgebraElem) -> Bool

Returns `true` if $a$ is integral and `false` otherwise.
"""
function is_integral(a::AbstractAssociativeAlgebraElem)
  f = minpoly(a)
  for i = 0:(degree(f) - 1)
    if !is_integral(coeff(f, i))
      return false
    end
  end
  return true
end

################################################################################
#
#  Idempotent
#
################################################################################

function is_idempotent(a::AbstractAssociativeAlgebraElem)
  return a^2 == a
end

function is_central(a::AbstractAssociativeAlgebraElem)
  return all(a * b == b * a for b in basis(parent(a)))
end

function is_central_idempotent(a::AbstractAssociativeAlgebraElem)
  return is_idempotent(a) && is_central(a)
end

################################################################################
#
#  Unary operations
#
################################################################################

function -(a::AbstractAssociativeAlgebraElem{T}) where {T}
  if _is_sparse(a)
    return parent(a)(-_coeffs_sparse(a))
  else
    v = T[ -coeff(a, i) for i in 1:dim(parent(a)) ]
    return parent(a)(v)
  end
end

################################################################################
#
#  Binary operations
#
################################################################################

function +(a::AbstractAssociativeAlgebraElem{T}, b::AbstractAssociativeAlgebraElem{T}) where {T}
  parent(a) != parent(b) && error("Parents don't match.")
  if !_is_sparse(a)
    v = Vector{T}(undef, dim(parent(a)))
    for i = 1:dim(parent(a))
      v[i] = coeff(a, i) + coeff(b, i)
    end
    return parent(a)(v)
  else
    vv = _coeffs_sparse(a) + _coeffs_sparse(b)
    return parent(a)(vv)
  end
end

function -(a::AbstractAssociativeAlgebraElem{T}, b::AbstractAssociativeAlgebraElem{T}) where {T}
  parent(a) != parent(b) && error("Parents don't match.")
  if _is_sparse(a)
    return parent(a)(_coeffs_sparse(a) - _coeffs_sparse(b))
  else
    v = Vector{T}(undef, dim(parent(a)))
    for i = 1:dim(parent(a))
      v[i] = coeff(a, i) - coeff(b, i)
    end
    return parent(a)(v)
  end
end

function *(a::AssociativeAlgebraElem{T}, b::AssociativeAlgebraElem{T}) where {T}
  parent(a) != parent(b) && error("Parents don't match.")

  ca = coefficients(a, copy = false)
  cb = coefficients(b, copy = false)

  A = parent(a)
  n = dim(A)
  c = A()
  t = base_ring(A)()
  mt = multiplication_table(A, copy = false)

  for i = 1:n
    cai = ca[i]
    if iszero(cai)
      continue
    end
    for j = 1:n
      t = mul!(t, cai, cb[j])
      if iszero(t)
        continue
      end
      for k = 1:n
        c.coeffs[k] = addmul!(c.coeffs[k], mt[i, j, k], t)
      end
    end
  end
  return c
end

function *(a::GroupAlgebraElem{T, S}, b::GroupAlgebraElem{T, S}) where {T, S}
  parent(a) != parent(b) && error("Parents don't match.")
  A = parent(a)
  fl, j, c = _is_group_algebra_monomial(b)
  if fl
    return _mul_group_elem(a, A.base_to_group[j], Val(false), c)
  end
  fl, j, c = _is_group_algebra_monomial(a)
  if fl
    return _mul_group_elem(b, A.base_to_group[j], Val(true), c)
  end
  if !_is_sparse(a)
    d = dim(A)
    v = Vector{T}(undef, d)
    for i in 1:d
      v[i] = zero(base_ring(A))
    end
    t = zero(base_ring(A))
    mt = multiplication_table(A, copy = false)
    acoeff = coefficients(a, copy = false)
    bcoeff = coefficients(b, copy = false)
    for i in 1:d
      if iszero(acoeff[i])
        continue
      end
      for j in 1:d
        k = mt[i, j]
        v[k] = addmul!(v[k], acoeff[i], bcoeff[j], t)
      end
    end
    return A(v)
  else
    return _mul_sparse(a, b)
  end
end

# Scratch for _mul_sparse, all zero between products
@attr Vector{Int} _sparse_mul_slot(A::GroupAlgebra) = Int[]

# One accumulator per product index, updated in place; the support is
# sorted once at the end.
function _mul_sparse(a::GroupAlgebraElem{T}, b::GroupAlgebraElem{T}) where {T}
  A = parent(a)
  if is_zero(_coeffs_sparse(a)) || is_zero(_coeffs_sparse(b))
    return zero(A)
  end
  bterms = collect(_coeffs_sparse(b)) # iterating can allocate coefficients, do that just once
  # slot[k] is the position in pos and vals of basis index k, or 0
  slot = _sparse_mul_slot(A)
  pos = Int[]
  vals = T[]
  h = _identity_elem(group(A)) # scratch; __elem_index copies it on insertion
  t = zero(base_ring(A)) # scratch for addmul!
  try
    for (i, ci) in _coeffs_sparse(a)
      gi = A.base_to_group[i]
      for (j, cj) in bterms
        gj = A.base_to_group[j]
        h = _op!(h, gi, gj)
        k = __elem_index(A, h)
        if k > length(slot)
          m = length(slot)
          resize!(slot, k)
          fill!(view(slot, m + 1:k), 0)
        end
        s = slot[k]
        if s == 0
          push!(pos, k)
          push!(vals, ci * cj)
          slot[k] = length(pos)
        else
          vals[s] = addmul!(vals[s], ci, cj, t)
        end
      end
    end
  finally
    fill!(view(slot, pos), 0) # clean for the next product, also after a throw
  end
  nz = findall(!is_zero, vals)
  return A(sparse_row(base_ring(A), pos[nz], vals[nz]))
end

function _is_group_algebra_monomial(a::GroupAlgebraElem)
  if _is_sparse(a)
    ca = _coeffs_sparse(a)
    if length(ca) == 1
      return true, ca.pos[1], ca.values[1]
    end
    i = isempty(ca) ? 1 : ca.pos[1]
    return false, 0, ca[i]
  end
  ca = coefficients(a, copy = false)
  j = 0
  # A second nonzero coefficient rules out singleton support.
  for i in 1:length(ca)
    if !iszero(ca[i])
      j != 0 && return (false, 0, ca[i])
      j = i
    end
  end
  return j == 0 ? (false, 0, ca[1]) : (true, j, ca[j])
end

# Integer coefficients can be copied without deepcopy's temporary IdDict.
# TODO: Replace this helper with mutable_copy once it is available.
_copy_group_algebra_coeff(c::ZZRingElem) = set!(ZZ(), c)
_copy_group_algebra_coeff(c) = deepcopy(c)

function *(a::GroupAlgebraElem{T, GroupAlgebra{T, S, R}}, g::R) where {T, S, R}
  return _mul_group_elem(a, g, Val(false))
end

function *(g::R, a::GroupAlgebraElem{T, GroupAlgebra{T, S, R}}) where {T, S, R}
  return _mul_group_elem(a, g, Val(true))
end

function _mul_group_elem(a::GroupAlgebraElem{T}, g, ::Val{left}, c = nothing) where {T, left}
  if c !== nothing && isone(c)
    return _mul_group_elem(a, g, Val(left))
  end
  A = parent(a)
  @req parent(g) == group(A) "Parents don't match"
  if _is_dense(a)
    j = A.group_to_base[g]
    mt = multiplication_table(A, copy = false)
    ca = coefficients(a, copy = false)
    v = Vector{T}(undef, dim(A))
    # Each row and column of the multiplication table is a permutation.
    for i in 1:dim(A)
      k = left ? mt[j, i] : mt[i, j]
      v[k] = c === nothing ? _copy_group_algebra_coeff(ca[i]) : (left ? c*ca[i] : ca[i]*c)
    end
    return A(v)
  else
    op = _op(A)
    ca = _coeffs_sparse(a)
    v = Tuple{Int, T}[]
    sizehint!(v, length(ca))
    for (i, ci) in ca
      h = left ? op(g, A.base_to_group[i]) : op(A.base_to_group[i], g)
      ci = c === nothing ? _copy_group_algebra_coeff(ci) : (left ? c*ci : ci*c)
      push!(v, (__elem_index(A, h), ci))
    end
    # Translation can change the order of the support indices.
    return A(sparse_row(base_ring(A), v))
  end
end

################################################################################
#
#  Coefficients of group algebra elements
#
################################################################################

@doc raw"""
    coeff(a::GroupAlgebraElem, g) -> RingElem

Return the coefficient of the group element $g$ in $a$. Also available as
`a[g]`.

The result may share memory with $a$ and must not be mutated.
"""
function coeff(a::GroupAlgebraElem{S, GroupAlgebra{S, T, U}}, g::U) where {S, T, U}
  # In sparse algebras, only group elements seen so far have an index.
  i = get(parent(a).group_to_base, g, nothing)
  if i === nothing
    return zero(base_ring(parent(a)))
  else
    return coeff(a, i)
  end
end

getindex(a::GroupAlgebraElem{S, GroupAlgebra{S, T, U}}, g::U) where {S, T, U} =
  coeff(a, g)

@doc raw"""
    length(a::GroupAlgebraElem) -> Int

Return the number of nonzero coefficients of $a$.
"""
function Base.length(a::GroupAlgebraElem)
  if _is_sparse(a)
    return length(_coeffs_sparse(a))
  else
    return count(!iszero, coefficients(a; copy = false))
  end
end

@doc raw"""
    support(a::GroupAlgebraElem) -> Vector

Return the group elements with nonzero coefficient in $a$.

The group elements may share memory with `parent(a)` and must not be mutated.
"""
function support(a::GroupAlgebraElem)
  A = parent(a)
  if _is_sparse(a)
    return [A.base_to_group[i] for (i, _) in _coeffs_sparse(a)]
  else
    ca = coefficients(a; copy = false)
    return [A.base_to_group[i] for i in 1:dim(A) if !iszero(ca[i])]
  end
end

@doc raw"""
    coefficients_and_support(a::GroupAlgebraElem)

Return an iterator over the pairs $(c, g)$ of a nonzero coefficient $c$ of $a$
and its group element $g$.

The pairs may share memory with $a$ and its parent and must not be mutated.
"""
function coefficients_and_support(a::GroupAlgebraElem)
  A = parent(a)
  if _is_sparse(a)
    return ((c, A.base_to_group[i]) for (i, c) in _coeffs_sparse(a))
  else
    ca = coefficients(a; copy = false)
    return ((ca[i], A.base_to_group[i]) for i in 1:dim(A) if !iszero(ca[i]))
  end
end

@doc raw"""
    augmentation(a::GroupAlgebraElem) -> RingElem

Return the image of $a$ under the augmentation map $R[G] \to R$, that is, the
sum of the coefficients of $a$.
"""
function augmentation(a::GroupAlgebraElem)
  R = base_ring(parent(a))
  if _is_sparse(a)
    return sum(c for (_, c) in _coeffs_sparse(a); init = zero(R))
  else
    return sum(coefficients(a; copy = false); init = zero(R))
  end
end

################################################################################
#
#  Unsafe operations
#
################################################################################

function zero!(a::GroupAlgebraElem)
  if _is_sparse(a)
    a.coeffs_sparse = zero!(a.coeffs_sparse)
  else
    for i in 1:dim(parent(a))
      a.coeffs[i] = zero!(a.coeffs[i])
    end
  end
  return a
end

function zero!(a::AssociativeAlgebraElem)
  for i in 1:dim(parent(a))
    a.coeffs[i] = zero!(a.coeffs[i])
  end
  return a
end

function add!(c::AbstractAssociativeAlgebraElem{T}, a::AbstractAssociativeAlgebraElem{T}, b::AbstractAssociativeAlgebraElem{T}) where {T}
  parent(a) != parent(b) && error("Parents don't match.")
  parent(c) != parent(b) && error("Parents don't match.")

  if _is_sparse(c)
    c.coeffs_sparse = add!(c.coeffs_sparse, a.coeffs_sparse, b.coeffs_sparse)
  else
    for i in 1:dim(parent(a))
      c.coeffs[i] = add!(c.coeffs[i], a.coeffs[i], b.coeffs[i])
    end
  end
  return c
end

function mul!(c::AbstractAssociativeAlgebraElem{T}, a::AbstractAssociativeAlgebraElem{T}, b::Union{T, Int, ZZRingElem}) where {T}
  parent(a) != parent(c) && error("Parents don't match.")

  if _is_sparse(c)
    c.coeffs_sparse = mul!(c.coeffs_sparse, a.coeffs_sparse, b)
  else
    for i in 1:dim(parent(a))
      c.coeffs[i] = mul!(c.coeffs[i], a.coeffs[i], b)
    end
  end
  return c
end

mul!(c::AbstractAssociativeAlgebraElem{T}, a::Union{T, Int, ZZRingElem}, b::AbstractAssociativeAlgebraElem{T}) where {T} = mul!(c, b, a)

function addmul!(c::AssociativeAlgebraElem{T}, a::AssociativeAlgebraElem{T}, b::Union{T, Int, ZZRingElem}, t::T) where {T}
  @req parent(a) === parent(c) "Parents don't match"

  acoeffs = coefficients(a, copy = false)
  for i in 1:dim(parent(a))
    c.coeffs[i] = addmul!(c.coeffs[i], acoeffs[i], b, t)
  end
  return c
end

addmul!(c::AssociativeAlgebraElem{T}, a::Union{T, Int, ZZRingElem}, b::AssociativeAlgebraElem{T}, t::T) where {T} = addmul!(c, b, a, t)

addmul!(c::AssociativeAlgebraElem{T}, a::AssociativeAlgebraElem{T}, b::Union{T, Int, ZZRingElem}) where {T} = addmul!(c, a, b, base_ring(parent(c))())

addmul!(c::AssociativeAlgebraElem{T}, a::Union{T, Int, ZZRingElem}, b::AssociativeAlgebraElem{T}) where {T} = addmul!(c, b, a)

function mul!(c::GroupAlgebraElem{T, S}, a::GroupAlgebraElem{T, S}, b::GroupAlgebraElem{T, S}) where {T, S}
  parent(a) != parent(b) && error("Parents don't match.")
  if _is_sparse(a)
    return a * b
  end
  A = parent(a)
  d = dim(A)

  if c === a || c === b
    z = parent(a)()
    z = mul!(z, a, b)
    return z
  end

  for i in 1:d
    c.coeffs[i] = zero!(c.coeffs[i])
  end

  mA = multiplication_table(A, copy = false)
  ca = coefficients(a, copy = false)
  cb = coefficients(b, copy = false)

  for i in 1:d
    for j in 1:d
      k = mA[i, j]
      c.coeffs[k] = addmul!(c.coeffs[k], ca[i], cb[j])
    end
  end

  return c
end

function mul!(c::AssociativeAlgebraElem{T}, a::AssociativeAlgebraElem{T}, b::AssociativeAlgebraElem{T}) where {T}
  if c === a || c === b
    z = parent(a)()
    return mul!(z, a, b)
  end

  A = parent(a)
  n = dim(A)
  t = base_ring(A)()
  s = base_ring(A)()

  acoeff = coefficients(a, copy = false)
  bcoeff = coefficients(b, copy = false)
  mt = multiplication_table(A, copy = false)

  for k in 1:n
    c.coeffs[k] = zero!(c.coeffs[k])
  end

  for i = 1:n
    ai = acoeff[i]
    if iszero(ai)
      continue
    end
    for j = 1:n
      t = mul!(t, ai, bcoeff[j])
      if iszero(t)
        continue
      end
      for k = 1:n
        s = mul!(s, mt[i, j, k], t)
        c.coeffs[k] = add!(c.coeffs[k], c.coeffs[k], s)
        #c.coeffs[k] += A.mult_table[i, j, k]*t
      end
    end
  end
  #@assert c == a * b
  return c
end

################################################################################
#
#  Division
#
################################################################################

function is_divisible_right(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem)
  return is_divisible(a, b, :right)[1]
end

function is_divisible_left(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem)
  return is_divisible(a, b, :left)[1]
end

# Tries to compute a/b if action is :right and b\a if action is :left
@doc raw"""
    is_divisible(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem, action::Symbol)
      -> Bool, AbstractAssociativeAlgebraElem

Returns `true` and an element $c$ such that $a = c \cdot b$ (if
`action == :right`) respectively $a = b \cdot c$ (if `action == :left`) if
such an element exists and `false` and $0$ otherwise.

For sparse group algebras, this is only implemented if $b$ is invertible
in the sense of `is_invertible`.
"""
function is_divisible(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem, action::Symbol)
  parent(a) != parent(b) && error("Parents don't match.")
  if _is_sparse(a)
    return _is_divisible_sparse(a, b, action)
  else
    # a/b = c <=> a = c*b, so we need to solve the system v_a = v_c*M_b for v_c

    A = parent(a)
    M = transpose(representation_matrix(b, action))
    va = matrix(base_ring(A), dim(A), 1, coefficients(a))
    # a could be a zero divisor, so there will not be a unique solution
    Ma = hcat(M, va)
    r = rref!(Ma)

    if r == 0 || all(iszero, [ Ma[r, i] for i = 1:dim(A) ])
      return false, A()
    end

    vc = _solve_ut(sub(Ma, 1:r, 1:dim(A)), sub(Ma, 1:r, (dim(A) + 1):(dim(A) + 1)))
    return true, A([ vc[i, 1] for i = 1:dim(A) ])
  end
end

function _is_divisible_sparse(a::GroupAlgebraElem, b::GroupAlgebraElem, action::Symbol)
  fl, binv = is_invertible(b)
  if !fl
    throw(NotImplementedError(:is_divisible, a, b, action))
  elseif action == :right
    return true, a * binv
  elseif action == :left
    return true, binv * a
  else
    error("Not yet implemented")
  end
end

# Computes a/b if action is :right and b\a if action is :left (and if this is possible)
function divexact(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem, action::Symbol; check::Bool=true)
  t, c = is_divisible(a, b, action)
  if !t
    error("Division not possible")
  end
  return c
end

@doc raw"""
    divexact_right(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem) -> AbstractAssociativeAlgebraElem

Returns an element $c$ such that $a = c \cdot b$.
"""
divexact_right(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem; check::Bool=true) = divexact(a, b, :right; check=check)

@doc raw"""
    divexact_left(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem) -> AbstractAssociativeAlgebraElem

Returns an element $c$ such that $a = b \cdot c$.
"""
divexact_left(a::AbstractAssociativeAlgebraElem, b::AbstractAssociativeAlgebraElem; check::Bool=true) = divexact(a, b, :left; check=check)

################################################################################
#
#  Ad hoc operations
#
################################################################################

function *(a::AbstractAssociativeAlgebraElem{S}, b::S) where {S <: RingElem}
  if !_is_sparse(a)
    return typeof(a)(parent(a), coefficients(a, copy = false).* Ref(b))
  else
    return typeof(a)(parent(a), _coeffs_sparse(a) * b)
  end
end

*(b::S, a::AbstractAssociativeAlgebraElem{S}) where {S <: RingElem} = a*b

*(a::AbstractAssociativeAlgebraElem{T}, b::Integer) where {T <: RingElem} = a*base_ring(parent(a))(b)

*(b::Integer, a::AbstractAssociativeAlgebraElem{T}) where {T <: RingElem} = a*b

dot(a::AbstractAssociativeAlgebraElem{T}, b::T) where {T <: RingElem} = a*b

dot(b::T, a::AbstractAssociativeAlgebraElem{T}) where {T <: RingElem} = b*a

dot(a::AbstractAssociativeAlgebraElem{T}, b::Integer) where {T <: RingElem} = a*b

dot(b::Integer, a::AbstractAssociativeAlgebraElem{T}) where {T <: RingElem} = b*a

dot(a::AbstractAssociativeAlgebraElem{T}, b::ZZRingElem) where {T <: RingElem} = a*b

dot(b::ZZRingElem, a::AbstractAssociativeAlgebraElem{T}) where {T <: RingElem} = b*a

function dot(c::Vector{T}, V::Vector{AssociativeAlgebraElem{T, StructureConstantAlgebra{T}}}) where T <: EuclideanRingResidueFieldElem{S} where S <: Union{Int, ZZRingElem}
  @assert length(c) == length(V)
  A = parent(V[1])
  res = zero(A)
  aux = zero(A)
  for i = 1:length(c)
    aux = mul!(aux, V[i], c[i])
    res = add!(res, res, aux)
  end
  return res
end

function dot(c::Vector{fpFieldElem}, V::Vector{AssociativeAlgebraElem{fpFieldElem, StructureConstantAlgebra{fpFieldElem}}})
  @assert length(c) == length(V)
  A = parent(V[1])
  res = zero(A)
  aux = zero(A)
  for i = 1:length(c)
    aux = mul!(aux, V[i], c[i])
    res = add!(res, res, aux)
  end
  return res
end

################################################################################
#
#  Inverse
#
################################################################################

@doc raw"""
    is_invertible(a::AbstractAssociativeAlgebraElem) -> Bool, AbstractAssociativeAlgebraElem

Returns `true` and $a^{-1}$ if $a$ is a unit and `false` and $0$ otherwise.

For sparse group algebras, this is only implemented for monomials and for
elements whose coefficient sum is not a unit.
"""
function is_invertible(a::AbstractAssociativeAlgebraElem)
  if _is_sparse(a)
    return _is_invertible_sparse(a)
  else
    return is_divisible(one(parent(a)), a, :right)
  end
end

# Units map to units under the augmentation.
# Beyond that, only monomials are decided.
function _is_invertible_sparse(a::GroupAlgebraElem)
  A = parent(a)
  fl, j, c = _is_group_algebra_monomial(a)
  if fl && is_unit(c)
    return true, A(_inv_group_elem(A.base_to_group[j])) * inv(c)
  end
  if is_unit(augmentation(a))
    throw(NotImplementedError(:is_invertible, a))
  end
  return false, zero(A)
end

@doc raw"""
    inv(a::AbstractAssociativeAlgebraElem) -> AbstractAssociativeAlgebraElem

Assuming $a$ is a unit this function returns $a^{-1}$.
"""
function inv(a::AbstractAssociativeAlgebraElem)
  t, b = is_invertible(a)
  if !t
    error("Element is not invertible")
  end
  return b
end

################################################################################
#
#  Exponentiation
#
################################################################################

function ^(a::AbstractAssociativeAlgebraElem, b::Int)
  if b == 0
    return one(parent(a))
  elseif b == 1
    return deepcopy(a)
  else
    if b < 0
      a = inv(a)
      b = -b
    end
    bit = ~((~UInt(0)) >> 1)
    while (UInt(bit) & b) == 0
      bit >>= 1
    end
    z = deepcopy(a)
    bit >>= 1
    while bit != 0
      z = mul!(z, z, z)
      if (UInt(bit) & b) != 0
        z = mul!(z, z, a)
      end
      bit >>= 1
    end
    return z
  end
end

function ^(a::AbstractAssociativeAlgebraElem, b::ZZRingElem)
  if fits(Int, b)
    return a^Int(b)
  end

  if iszero(b)
    return one(parent(a))
  end

  if isone(b)
    return deepcopy(a)
  end

  if b < 0
    a = inv(a)
    b = -b
  end

  if mod(b, 2) == 0
    c = a^(div(b, 2))
    return c*c
  elseif mod(b, 2) == 1
    return a^(b - 1)*a
  else
    error("This should not happen")
  end
end

################################################################################
#
#  Parent object overloading
#
################################################################################

function (A::StructureConstantAlgebra{T})() where {T}
  if iszero(A)
    return A(T[])
  end
  return AssociativeAlgebraElem{T, StructureConstantAlgebra{T}}(A)
end

function (A::QuaternionAlgebra{T})() where {T}
  return AssociativeAlgebraElem{T, StructureConstantAlgebra{T}}(A)
end

(A::GroupAlgebra{T, S, R})() where {T, S, R} = GroupAlgebraElem{T, typeof(A)}(A)

function (A::StructureConstantAlgebra{T})(c::Vector; copy::Bool = true) where {T}
  return _create_element_from_vector(A, c; copy)
end

function _create_element_from_vector(A::AbstractAssociativeAlgebra{T}, c::Vector; copy::Bool = true) where {T}
  length(c) != dim(A) && error("Dimensions don't match.")
  if eltype(c) === T
    _c = c
  else
    _c = convert(Vector{T}, map(base_ring(A), c))::Vector{T}
  end
  if copy
    return AssociativeAlgebraElem{T, typeof(A)}(A, deepcopy(_c))
  else
    return AssociativeAlgebraElem{T, typeof(A)}(A, _c)
  end
end

function (A::QuaternionAlgebra{T})(c::Vector; copy::Bool = true) where {T}
  return _create_element_from_vector(A, c; copy)
end

function Base.getindex(A::AbstractAssociativeAlgebra{T}, i::Int) where {T}
  (i < 1 || i > dim(A)) && error("Index must be in range $(1:dim(A))")
  return basis(A)[i]
end

#function (A::GroupAlgebra{T, S, R})(c::Vector{T}) where {T, S, R}
#  length(c) != dim(A) && error("Dimensions don't match.")
#  return GroupAlgebraElem{T, typeof(A)}(A, deepcopy(c))
#end

function (A::GroupAlgebra{T, S, R})(c::R) where {T, S, R}
  return GroupAlgebraElem{T, typeof(A)}(A, c)
end

function (A::GroupAlgebra{T, S, R})(d::Dict{R, <: Any}) where {T, S, R}
  K = base_ring(A)
  dd = sparse_row(base_ring(A), [(__elem_index(A, g), K(i)) for (g, i) in d])
  if _is_dense(A)
    return GroupAlgebraElem{T, typeof(A)}(A, Vector(dd, dim(A)))
  else
    return GroupAlgebraElem{T, typeof(A)}(A, dd)
  end
end

function (A::GroupAlgebra{T, S, R})(x0::Pair{R}, x::Pair{R}...) where {T, S, R}
  return A(Dict(x0, x...))
end

# Generic.Mat needs it
function (A::AbstractAssociativeAlgebra)(a::AssociativeAlgebraElem)
  @assert parent(a) == A "Wrong parent"
  return a
end

function (A::GroupAlgebra)(a::GroupAlgebraElem)
  @assert parent(a) == A "Wrong parent"
  return a
end

function (A::MatAlgebra)(a::MatAlgebraElem)
  @assert parent(a) == A "Wrong parent"
  return a
end

# For polynomial substitution

function (A::AbstractAssociativeAlgebra)(a::Union{Integer, ZZRingElem, Rational{<: Integer}})
  return A(base_ring(A)(a))
end

#function (A::AbstractAssociativeAlgebra{S})(a::S) where {S <: RingElem}
#  return a*one(A)
#end

(A::AbstractAssociativeAlgebra{T})(x::T) where {T <: RingElem} = x * one(A)

(A::AbstractAssociativeAlgebra{T})(x::T) where {T <: AssociativeAlgebraElem} = x * one(A)

# resolve ambiguity
(A::AbstractAssociativeAlgebra{T})(x::ZZRingElem) where {ZZRingElem <: T <: RingElem} = x * one(A)


################################################################################
#
#  String I/O
#
################################################################################

function show(io::IO, a::AbstractAssociativeAlgebraElem)
  if get(io, :compact, false)
    print(io, coefficients(a, copy = false))
  else
    ve = Expr(:vect)
    for ci in coefficients(a, copy = false)
      push!(ve.args, AbstractAlgebra.expressify(ci, context = io))
    end
    print(io, AbstractAlgebra.expr_to_string(AbstractAlgebra.canonicalize(ve)))
  end
end

function show(io::IO, a::GroupAlgebraElem)
  AbstractAlgebra.show_via_expressify(io, a; context = io)
end

# Elements of additive groups are written as `e(g)`, so that e.g. the identity
# `e(0)` is distinguishable from the zero element.
function AbstractAlgebra.expressify(a::GroupAlgebraElem; context = nothing)
  gcontext = IOContext(something(context, devnull), :compact => true)
  sum = Expr(:call, :+)
  for (c, g) in coefficients_and_support(a)
    eg = AbstractAlgebra.expressify(g; context = gcontext)
    if g isa AbstractAlgebra.AdditiveGroupElem
      eg = Expr(:call, :e, eg)
    end
    push!(sum.args, Expr(:call, :*, AbstractAlgebra.expressify(c; context), eg))
  end
  return sum
end

################################################################################
#
#  Deepcopy
#
################################################################################

function Base.deepcopy_internal(a::AbstractAssociativeAlgebraElem{T}, dict::IdDict) where {T}
  b = parent(a)()
  for x in fieldnames(typeof(a))
    if x != :parent && isdefined(a, x)
      setfield!(b, x, Base.deepcopy_internal(getfield(a, x), dict))
    end
  end
  return b
end

Base.copy(a::AbstractAssociativeAlgebraElem) = deepcopy(a)

################################################################################
#
#  Hashing
#
################################################################################

function Base.hash(a::AbstractAssociativeAlgebraElem{T}, h::UInt) where {T}
  if _is_sparse(a)
    return Base.hash(_coeffs_sparse(a), h)
  else
    return Base.hash(coefficients(a, copy = false), h)
  end
end

################################################################################
#
#  Equality
#
################################################################################

function ==(a::AbstractAssociativeAlgebraElem{T}, b::AbstractAssociativeAlgebraElem{T}) where {T}
  parent(a) != parent(b) && return false
  if !_is_sparse(a)
    return coefficients(a, copy = false) == coefficients(b, copy = false)
  else
    return _coeffs_sparse(a) == _coeffs_sparse(b)
  end
end

################################################################################
#
#  Minpoly / (reduced) charpoly
#
################################################################################

@doc raw"""
    minpoly(a::AbstractAssociativeAlgebraElem) -> PolyRingElem

Returns the minimal polynomial of $a$ as a polynomial over
`base_ring(algebra(a))`.
"""
function Generic.minpoly(a::AbstractAssociativeAlgebraElem)
  return minpoly(representation_matrix(a))
end

function Generic.minpoly(R::PolyRing, a::AbstractAssociativeAlgebraElem)
  return minpoly(R, representation_matrix(a))
end

@doc raw"""
    charpoly(a::AbstractAssociativeAlgebraElem) -> PolyRingElem

Returns the characteristic polynomial of $a$ as a polynomial over
`base_ring(algebra(a))`.
"""
function charpoly(a::AbstractAssociativeAlgebraElem)
  return charpoly(representation_matrix(a))
end

function charpoly(R::PolyRing, a::AbstractAssociativeAlgebraElem)
  return charpoly(R, representation_matrix(a))
end

function _reduced_charpoly_simple(a::AbstractAssociativeAlgebraElem, R::PolyRing)
  A = parent(a)
  @assert is_simple(A)

  M = representation_matrix(a)
  f = charpoly(R, M)
  sf_fac = factor_squarefree(f)

  d = dimension_of_center(A)
  n = divexact(dim(A), d)
  m = isqrt(n)
  @assert m^2 == n

  g = one(R)
  for (h, e) in sf_fac
    q, r = divrem(e, m)
    @assert iszero(r)
    g = mul!(g, g, h^q)
  end

  u = unit(sf_fac)
  if !isone(u)
    fl, uu = is_power(coeff(u, 0), m)
    @assert fl
    g = uu * g
  end

  return g
end

@doc raw"""
    reduced_charpoly(a::AbstractAssociativeAlgebraElem) -> PolyRingElem

Returns the reduced characteristic polynomial of $a$ as a polynomial over
`base_ring(algebra(a))`.
"""
function reduced_charpoly(a::AbstractAssociativeAlgebraElem)
  A = parent(a)
  R = polynomial_ring(base_ring(A), "x", cached = false)[1]
  W = decompose(A)
  f = one(R)
  for (B, BtoA) in W
    f *= _reduced_charpoly_simple(BtoA\a, R)
  end
  return f
end

################################################################################
#
#  Representation matrix
#
################################################################################

function elem_to_mat_row!(M::MatElem{T}, i::Int, a::AbstractAssociativeAlgebraElem{T}) where T
  ca = coefficients(a, copy = false)
  for c = 1:ncols(M)
    if M isa QQMatrix
      M[i, c] = ca[c]
    else
      M[i, c] = deepcopy(ca[c])
    end
  end
  return nothing
end

function elem_from_mat_row(A::AbstractAssociativeAlgebra{T}, M::MatElem{T}, i::Int) where T
  a = A()
  for c = 1:ncols(M)
    a.coeffs[c] = deepcopy(M[i, c])
  end
  return a
end

function elem_to_mat_row!(x::ZZMatrix, i::Int, d::ZZRingElem, a::AbstractAssociativeAlgebraElem{QQFieldElem})
  z = zero_matrix(QQ, 1, ncols(x))
  elem_to_mat_row!(z, 1, a)
  z_q = FakeFmpqMat(z)

  for j in 1:ncols(x)
    x[i, j] = z_q.num[1, j]
  end

  set!(d, z_q.den)
  return nothing
end

function elem_from_mat_row(A::AbstractAssociativeAlgebra{QQFieldElem}, M::ZZMatrix, i::Int, d::ZZRingElem = ZZRingElem(1))
  a = A()
  for j in 1:ncols(M)
    a.coeffs[j] = QQFieldElem(M[i, j], d)
  end
  return a
end

@doc raw"""
    representation_matrix(a::AbstractAssociativeAlgebraElem, action::Symbol = :left) -> MatElem

Returns a matrix over `base_ring(algebra(a))` representing multiplication with
$a$ with respect to the basis of `algebra(a)`.
The multiplication is from the left if `action == :left` and from the right if
`action == :right`.
"""
function representation_matrix(a::GroupAlgebraElem, action::Symbol=:left)
  A = parent(a)
  acoeff = coefficients(a, copy = false)
  mt = multiplication_table(A, copy = false)
  M = zero_matrix(base_ring(A), dim(A), dim(A))
  if action == :left
    for i = 1:dim(A)
      for j = 1:dim(A)
        _set_to_copy!(M, i, mt[j, i], acoeff[j]) # M[i, mt[j, i]] = deepcopy(acoeff[j])
      end
    end
  elseif action == :right
    for i = 1:dim(A)
      for j = 1:dim(A)
        _set_to_copy!(M, i, mt[i, j], acoeff[j]) # M[i, mt[i, j] = deepcopy(acoeff[j])
      end
    end
  else
    error("Not yet implemented")
  end
  return M
end

_set_to_copy!(M::QQMatrix, i, j, c) = M[i, j] = c

_set_to_copy!(M, i, j, c) = M[i, j] = deepcopy(c)

function _addmul!(M::MatrixElem, i, j, b, c, temp = nothing)
  return M[i, j] = addmul!(M[i, j], b, c)
end

function _addmul!(M::QQMatrix, i, j, a::QQFieldElem, b::QQFieldElem, temp = nothing)
  GC.@preserve M begin
    c = mat_entry_ptr(M, i, j)
    addmul!(c, a, b)
  end
end

function _addmul!(M::FqMatrix, i, j, a::FqFieldElem, b::FqFieldElem, temp = base_ring(M)())
  GC.@preserve M begin
    c = mat_entry_ptr(M, i, j)
    mul!(temp, a, b)
    ccall((:fq_default_add, libflint), Nothing, (Ptr{FqFieldElem}, Ptr{FqFieldElem}, Ref{FqFieldElem}, Ref{FqField}), c, c, temp, base_ring(M))
  end
end

function representation_matrix!(a::Union{AssociativeAlgebraElem, MatAlgebraElem}, M::MatElem, action::Symbol = :left)
  A = parent(a)
  acoeff = coefficients(a, copy = false)
  mt = multiplication_table(A, copy = false)
  if base_ring(A) isa QQField
    temp = nothing
  else
    temp = base_ring(A)()
  end
  GC.@preserve M begin
    if action == :left
      for i = 1:dim(A)
        if iszero(acoeff[i])
          continue
        end
        for j = 1:dim(A)
          for k = 1:dim(A)
            _addmul!(M, j, k, acoeff[i], mt[i, j, k], temp)
            #M[j, k] += acoeff[i] * mt[i, j, k]
          end
        end
      end
    elseif action == :right
      for i = 1:dim(A)
        if iszero(coeff(a, i))
          continue
        end
        for j = 1:dim(A)
          for k = 1:dim(A)
            _addmul!(M, j, k, acoeff[i], mt[j, i, k]) # M[j, k] += acoeff[i] * mt[j, i, k]
          end
        end
      end
    else
      error("Not yet implemented")
    end
  end
  return M
end

function representation_matrix(a::Union{ AssociativeAlgebraElem, MatAlgebraElem }, action::Symbol = :left)
  A = parent(a)
  M = zero_matrix(base_ring(A), dim(A), dim(A))
  representation_matrix!(a, M, action)
  return M
end

################################################################################
#
#  isone/iszero
#
################################################################################

isone(a::AbstractAssociativeAlgebraElem) = a == one(parent(a))

function iszero(a::AbstractAssociativeAlgebraElem)
  if _is_sparse(a)
    return length(_coeffs_sparse(a)) == 0
  end
  return all(iszero, coefficients(a, copy = false))
end

################################################################################
#
#  (Reduced) trace
#
################################################################################

#function tr(x::AbstractAssociativeAlgebraElem)
#  return tr(representation_matrix(x))
#end

@doc raw"""
    tr(x::AbstractAssociativeAlgebraElem{T}) where T -> T

Returns the trace of $x$.
"""
function tr(x::AbstractAssociativeAlgebraElem{T}) where T
  A=parent(x)
  _assure_trace_basis(A)
  tr=zero(base_ring(A))
  for i=1:dim(A)
    tr = add!(tr, tr, coeff(x, i)*A.trace_basis_elem[i])
  end
  return tr
end

#function _tr(x::AssociativeAlgebraElem{T}) where {T}
#  return trace(representation_matrix(x))
#end

@doc raw"""
    trred(x::AbstractAssociativeAlgebraElem{T}) where T -> T

Returns the reduced trace of $x$.
"""
function trred(a::AbstractAssociativeAlgebraElem)
  A = parent(a)
  if is_simple_known(A) && A.is_simple == 1
    d = dimension_of_center(A)
    n = divexact(dim(A), d)
    m = isqrt(n)
    @assert m^2 == n
    if iszero(base_ring(A)(m))
      # The regular trace is m times the reduced trace, so division by m
      # is unavailable here. Use the defining characteristic coefficient
      # (Voight, Quaternion Algebras, Definition 7.8.9).
      R = polynomial_ring(base_ring(A), "x"; cached = false)[1]
      f = _reduced_charpoly_simple(a, R)
      return -coeff(f, degree(f) - 1)
    end
    return divexact(tr(a), m)
  else
    W = decompose(A)
    t = zero(base_ring(A))
    for (B, BtoA) in W
      t = t + trred(BtoA\(a))
    end
    return t
  end
end

################################################################################
#
#  (Reduced) norm
#
################################################################################

@doc raw"""
    norm(x::AbstractAssociativeAlgebraElem{T}) where T -> T

Returns the norm of $x$.
"""
function norm(a::AbstractAssociativeAlgebraElem{QQFieldElem})
  return abs(det(representation_matrix(a)))
end

function norm(a::AbstractAssociativeAlgebraElem)
  return det(representation_matrix(a))
end

@doc raw"""
    normred(x::AbstractAssociativeAlgebraElem{T}) where T -> T

Returns the reduced norm of $x$.
"""
function normred(a::AbstractAssociativeAlgebraElem{T}) where {T}
  f = reduced_charpoly(a)
  n = degree(f)
  if iseven(n)
    return coeff(f, 0)
  else
    return -coeff(f, 0)
  end
end

function _normred_over_center_simple(a::AbstractAssociativeAlgebraElem, ZtoA::AbsAlgAssMor)
  A = parent(a)
  Z = domain(ZtoA)
  fields = as_number_fields(Z)
  @assert length(fields) == 1
  K, ZtoK = fields[1]
  B, BtoA = _as_algebra_over_center(A)
  @assert base_ring(B) === K
  n = normred(BtoA\(a))
  return ZtoK\(n)
end

# Computes the norm of algebra(a) considered as an algebra over its centre.
# ZtoA should be center(algebra(a))[2]
function normred_over_center(a::AbstractAssociativeAlgebraElem, ZtoA::AbsAlgAssMor)
  A = parent(a)
  Adec = decompose(A)
  n = zero(domain(ZtoA))
  for (B, BtoA) in Adec
    _, ZtoB = center(B)
    n1 = _normred_over_center_simple(BtoA\a, ZtoB)
    t, n2 = has_preimage_with_preimage(ZtoA, BtoA(ZtoB(n1)))
    n += n2
  end
  return n
end

function normred(x::FacElem{S, T}) where { S <: AbstractAssociativeAlgebraElem, T <: AbstractAssociativeAlgebra }
  K = base_ring(base_ring(parent(x)))
  @assert is_commutative(K) # so, it doesn't matter in which order we compute the norms
  n = one(K)
  for (b, e) in x.fac
    n *= normred(b)^e
  end
  return n
end

################################################################################
#
#  Gram matrix of reduced trace
#
################################################################################

@doc raw"""
    trred_matrix(A::Vector{ <: AssociativeAlgebraElem}) -> MatElem

Returns a matrix $M$ such that $M_{ij} = \mathrm{tr}(A_i \cdot A_j)$ where
$\mathrm{tr}$ is the reduced trace.
"""
function trred_matrix(A::Vector{<: AbstractAssociativeAlgebraElem})
  n = length(A)
  n == 0 && error("Array must be non-empty")
  K = base_ring(parent(A[1]))
  M = zero_matrix(K, n, n)
  for i in 1:n
    for j in 1:n
      M[i, j] = trred(A[i] * A[j])
    end
  end
  return M
end

################################################################################
#
#  Field access
#
################################################################################

@doc raw"""
    coefficients(a::AbsAlgAbsElem; copy::Bool = true) -> Vector{RingElem}

Returns the coefficients of $a$ in the basis of `algebra(a)`.

Not implemented for sparse group algebras, which have no fixed basis order.
"""
function coefficients(a::AbstractAssociativeAlgebraElem; copy::Bool = true)
  if _is_sparse(a)
    throw(NotImplementedError(:coefficients, a))
  else
    return copy ? deepcopy(a.coeffs) : a.coeffs
  end
end

@doc raw"""
    coeff(a::AbstractAssociativeAlgebraElem, i::Int) -> RingElem

Return the $i$-th coefficient of $a$ in the basis of `parent(a)`.

The result may share memory with $a$ and must not be mutated.
"""
coeff(a::AbstractAssociativeAlgebraElem, i::Int) = a.coeffs[i]

function coeff(a::GroupAlgebraElem, i::Int)
  if _is_sparse(a)
    A = parent(a)
    G = group(A)
    i < 1 && throw(BoundsError(a, i))
    # indices are assigned lazily, up to the group order; cheap checks first
    if i > length(A.base_to_group) && is_finite(G) && i > order(G)
      throw(BoundsError(a, i))
    end
    return _coeffs_sparse(a)[i]
  else
    return a.coeffs[i]
  end
end

################################################################################
#
#  Denominator
#
################################################################################

function denominator(x::AbstractAssociativeAlgebraElem)
  if _is_sparse(x)
    d = [ denominator(y) for (_, y) in _coeffs_sparse(x) ]
    # `lcm` rejects an empty vector, which the zero element gives.
    return isempty(d) ? denominator(zero(base_ring(parent(x)))) : lcm(d)
  else
    return lcm([ denominator(y) for y in coefficients(x, copy = false) ])
  end
end

################################################################################
#
#  Jordan-Chevalley decomposition
#
################################################################################

function _gcdx3(a, b, c)
  g, u, v = gcdx(b, c)
  g, s, t = gcdx(a, g)
  @assert s * a + u * t * b + v * t * c == g
  return g, s, u * t, v * t
end

# Algorithm 5.1 of Lenstra-Silverberg, Algorithms for Commutative Algebras Over the Rational Numbers
# (they only state it for QQ, but should be valid in charcteristic zero
function jordan_chevalley_decomposition(x::AbstractAssociativeAlgebraElem)
  @req is_commutative(parent(x)) "Algebra must be commutative"
  @req is_zero(characteristic(base_ring(parent(x)))) "Base field must be of characteristic zero"
  g = minpoly(x)
  gp = derivative(g)
  ggpgcd = gcd(g, gp)
  ghat = divexact(g, ggpgcd)
  ghatp = derivative(ghat)
  m = zero_matrix(base_ring(gp), degree(ggpgcd), degree(ggpgcd))
  h = mod(ghatp, ggpgcd)
  for l in 0:degree(h)
    m[1, l + 1] = coeff(h, l)
  end
  for i in 1:(degree(ggpgcd)-1)
    h = mod(i * shift_left(ghat, i - 1) + shift_left(ghatp, i), ggpgcd)
    for l in 0:degree(h)
      m[i + 1, l + 1] = coeff(h, l)
    end
  end
  v = zeros_array(QQ, degree(ggpgcd))
  if length(v) > 0
    v[1] = 1
  end
  fl, _q = can_solve_with_solution(m, v; side = :left)
  @assert fl
  q = parent(g)(_q)
  v = q(x)*ghat(x)
  u = x - v
  return u, v
end
