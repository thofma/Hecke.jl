################################################################################
#
#  Ambient space
#
################################################################################

@doc raw"""
    has_ambient_space(L::AbstractLat) -> Bool

Return whether the ambient space of the lattice `L` is set.
"""
function has_ambient_space(L::AbstractLat)
  return isdefined(L, :space)
end

@doc raw"""
    ambient_space(L::AbstractLat) -> AbstractSpace

Return the ambient space of the lattice `L`. If the ambient space is not known, an
error is raised.
"""
function ambient_space(L::AbstractLat)
  if !has_ambient_space(L)
    B = matrix(pseudo_matrix(L))
    @assert isone(B)
    L.space = rational_span(L)
  end
  return L.space
end

################################################################################
#
#  Rational span
#
################################################################################

@doc raw"""
    rational_span(L::AbstractLat) -> AbstractSpace

Return the rational span of the lattice `L`.
"""
rational_span(::AbstractLat)

################################################################################
#
#  Diagonal
#
################################################################################

@doc raw"""
    diagonal_of_rational_span(L::AbstractLat) -> Vector

Return the diagonal of the rational span of the lattice `L`.
"""
function diagonal_of_rational_span(L::AbstractLat)
  D, _ = _gram_schmidt(gram_matrix_of_rational_span(L), involution(L))
  return diagonal(D)
end

################################################################################
#
#  Module properties
#
################################################################################

@doc raw"""
    pseudo_matrix(L::AbstractLat) -> PMat

Return a basis pseudo-matrix of the lattice `L`.
"""
pseudo_matrix(L::AbstractLat) = L.pmat

@doc raw"""
    pseudo_basis(L::AbstractLat) -> Vector{Tuple{Vector, Ideal}}

Return a pseudo-basis of the lattice `L`.
"""
function pseudo_basis(L::AbstractLat)
  M = matrix(pseudo_matrix(L))
  LpM = pseudo_matrix(L)
  O = base_ring(LpM)
  z = Vector{Tuple{Vector{elem_type(nf(O))}, fractional_ideal_type(O)}}(undef, nrows(M))
  for i in 1:nrows(M)
    z[i] = (elem_type(base_ring(M))[ M[i, j] for j in 1:ncols(M) ],
            coefficient_ideals(LpM)[i])
  end
  return z
end

@doc raw"""
    coefficient_ideals(L::AbstractLat) -> Vector{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}}

Return the coefficient ideals of a pseudo-basis of the lattice `L`.
"""
coefficient_ideals(L::AbstractLat) = coefficient_ideals(pseudo_matrix(L))

@doc raw"""
    basis_matrix_of_rational_span(L::AbstractLat) -> MatElem

Return a basis matrix of the rational span of the lattice `L`.
"""
basis_matrix_of_rational_span(L::AbstractLat) = matrix(pseudo_matrix(L))

@doc raw"""
    base_field(L::AbstractLat) -> Field

Return the algebra over which the rational span of the lattice `L` is defined.
"""
base_field(L::AbstractLat) = L.base_algebra

@doc raw"""
    base_ring(L::AbstractLat) -> Ring

Return the order over which the lattice `L` is defined.
"""
base_ring(L::AbstractLat) = base_ring(L.pmat)

@doc raw"""
    fixed_field(L::AbstractLat) -> Field

Returns the fixed field of the involution of the lattice `L`.
"""
fixed_field(L::AbstractLat) = fixed_field(rational_span(L))

@doc raw"""
    fixed_ring(L::AbstractLat) -> Ring

Return the maximal order in the fixed field of the lattice `L`.
"""
fixed_ring(L::AbstractLat) = maximal_order(fixed_field(L))

@doc raw"""
    involution(L::AbstractLat) -> Map

Return the involution of the rational span of the lattice `L`.
"""
involution(::AbstractLat)

@doc raw"""
    rank(L::AbstractLat) -> Int

Return the rank of the underlying module of the lattice `L`.
"""
rank(L::AbstractLat) = dim(rational_span(L))

@doc raw"""
    degree(L::AbstractLat) -> Int

Return the dimension of the ambient space of the lattice `L`.
"""
function degree(L::AbstractLat)
  if isdefined(L, :space)
    return dim(L.space)
  else
    return ncols(L.pmat.matrix)
  end
end

@doc raw"""
    is_sublattice(L::AbstractLat, M::AbstractLat) -> Bool

Return whether `M` is a sublattice of the lattice `L`.
"""
function is_sublattice(L::AbstractLat, M::AbstractLat)
  if L === M
    return true
  end

  if ambient_space(L) != ambient_space(M)
    return false
  end

  return _spans_subset_of_pseudohnf(pseudo_matrix(M), _pseudo_hnf(L); shape = :lowerleft)
end

@doc raw"""
    issubset(M::AbstractLat, L::AbstractLat) -> Bool

Return whether `M` is a subset of the lattice `L`.
"""
Base.issubset(M::AbstractLat, L::AbstractLat) = is_sublattice(L, M)

################################################################################
#
#  Pseudo-HNF
#
################################################################################

# Return a lowerleft pseudo hnf
function _pseudo_hnf(L::AbstractLat)
  get_attribute!(L, :pseudo_hnf) do
    pseudo_hnf(pseudo_matrix(L), :lowerleft)
  end::typeof(L.pmat)
end

################################################################################
#
#  Equality and hash
#
################################################################################

function Base.:(==)(L::AbstractLat, M::AbstractLat)
  if L === M
    return true
  end
  if ambient_space(L) != ambient_space(M)
    return false
  end
  return pseudo_hnf(pseudo_matrix(L), :lowerleft) == pseudo_hnf(pseudo_matrix(M), :lowerleft)
end

function Base.hash(L::AbstractLat, u::UInt)
  V = ambient_space(L)
  B = _pseudo_hnf(L)
  # Pseudo-hnf are unique for lattices in a given space. Since we require that
  # equal lattices lie in the same space, we just have to hash and compare the
  # space and the pseudo lattice. Here equality for spaces is strong (`===`).
  h = xor(hash(V), hash(B))
  return xor(h, u)
end

################################################################################
#
#  Gram matrix
#
################################################################################

@doc raw"""
    gram_matrix_of_rational_span(L::AbstractLat) -> MatElem

Return the Gram matrix of the rational span of the lattice `L`.
"""
function gram_matrix_of_rational_span(L::AbstractLat)
  if isdefined(L, :gram)
    return L.gram
  else
    return gram_matrix(ambient_space(L), L.pmat.matrix)
  end
end

################################################################################
#
#  Generators
#
################################################################################

# Check if one really needs minimal
# Steinitz form is not pretty

@doc raw"""
    gens(L::AbstractLat; minimal = false) -> Vector{Vector}

Return a set of generators of the lattice `L` over the base ring of `L`.

If `minimal == true`, the number of generators is minimal. Note that computing
minimal generators is expensive.
"""
function gens(L::AbstractLat; minimal::Bool = false)
  K = nf(base_ring(L))
  T = elem_type(K)
  if !minimal
    if isdefined(L, :generators)
      return L.generators::Vector{Vector{T}}
    end
    v = Vector{T}[]
    St = pseudo_matrix(L)
    d = ncols(St)
    for i in 1:nrows(St)
      if base_ring(L) isa AbsSimpleNumFieldOrder
        I = numerator(coefficient_ideals(St)[i])
        den = denominator(coefficient_ideals(St)[i])
        _assure_weakly_normal_presentation(I)
        push!(v, T[K(I.gen_one)//den * matrix(St)[i, j] for j in 1:d])
        push!(v, T[K(I.gen_two)//den * matrix(St)[i, j] for j in 1:d])
      else
        I = numerator(coefficient_ideals(St)[i])
        den = denominator(coefficient_ideals(St)[i])
        for g in absolute_basis(I)
          push!(v, T[K(g)//den * matrix(St)[i, j] for j in 1:d])
        end
      end
    end
    L.generators = v
    return v
  else # minimal
    if isdefined(L, :minimal_generators)
      return L.minimal_generators::Vector{Vector{T}}
    end
    St = steinitz_form(pseudo_matrix(L))
    d = nrows(St)
    n = degree(L)
    v = Vector{T}[]
    if d == 0
      L.minimal_generators = v
      return v
    end
    for i in 1:(d - 1)
      #@assert is_principal(coefficient_ideals(St)[i])[1]
      push!(v, T[matrix(St)[i, j] for j in 1:n])
    end

    I = numerator(coefficient_ideals(St)[d])
    den = denominator(coefficient_ideals(St)[d])
    if base_ring(L) isa AbsSimpleNumFieldOrder
      b, a = is_principal_with_data(I)
      if b
        push!(v, T[K(a)//den * matrix(St)[d, j] for j in 1:n])
      else
        _assure_weakly_normal_presentation(I)
        push!(v, T[K(I.gen_one)//den * matrix(St)[d, j] for j in 1:n])
        push!(v, T[K(I.gen_two)//den * matrix(St)[d, j] for j in 1:n])
      end
    else
      for g in absolute_basis(I)
        push!(v, T[K(g)//den * matrix(St)[d, j] for j in 1:n])
      end
    end
  end

  L.minimal_generators = v

  return v
end

###############################################################################
#
# Constructors
#
###############################################################################

@doc raw"""
    lattice(V::AbstractSpace, B::PMat ; check::Bool = true) -> AbstractLat

Given an ambient space `V` and a pseudo-matrix `B`, return the lattice spanned
by the pseudo-matrix `B` inside `V`. If `V` is hermitian (resp. quadratic) then
the output is a hermitian (resp. quadratic) lattice.

By default, `B` is checked to be of full rank. This test can be disabled by setting
`check` to false.
"""
lattice(V::AbstractSpace, B::PMat ; check::Bool = true)

@doc raw"""
    lattice(V::AbstractSpace, basis::MatElem ; check::Bool = true) -> AbstractLat

Given an ambient space `V` and a matrix `basis`, return the lattice spanned
by the rows of `basis` inside `V`. If `V` is hermitian (resp. quadratic) then
the output is a hermitian (resp. quadratic) lattice.

By default, `basis` is checked to be of full rank. This test can be disabled by setting
`check` to false.
"""
lattice(V::AbstractSpace, basis::MatElem ; check::Bool = true) = lattice(V, pseudo_matrix(basis); check)

@doc raw"""
    lattice(V::AbstractSpace, gens::Vector) -> AbstractLat

Given an ambient space `V` and a list of generators `gens`, return the lattice
spanned by `gens` in `V`. If `V` is hermitian (resp. quadratic) then the output
is a hermitian (resp. quadratic) lattice.

If `gens` is empty, the function returns the zero lattice in `V`.
"""
function lattice(V::Hecke.AbstractSpace, _gens::Vector)
  if length(_gens) == 0
    pm = pseudo_matrix(matrix(base_ring(V), 0, dim(V), []))
    return lattice(V, pm; check = false)
  end
  @assert length(_gens[1]) > 0
  @req all(v -> length(v) == length(_gens[1]), _gens) "All vectors in gens must be of the same length"
  @req length(_gens[1]) == dim(V) "Incompatible arguments: the length of the elements of gens must correspond to the dimension of V"
  F = base_ring(V)
  gens = [map(F, v) for v in _gens]
  M = zero_matrix(F, length(gens), length(gens[1]))
  for i=1:nrows(M)
    for j=1:ncols(M)
      M[i,j] = gens[i][j]
    end
  end
  pm = pseudo_hnf(pseudo_matrix(M), :lowerleft)
  i = 1
  while is_zero_row(pm.matrix, i)
    i += 1
  end
  pm = sub(pm, i:nrows(pm), 1:ncols(pm))
  L = lattice(V, pm; check = false)
  L.generators = gens
  return L
end

@doc raw"""
    lattice(V::AbstractSpace) -> AbstractLat

Given an ambient space `V`, return the lattice with the standard basis
matrix. If `V` is hermitian (resp. quadratic) then the output is a hermitian
(resp. quadratic) lattice.
"""
lattice(V::AbstractSpace) = lattice(V, identity_matrix(base_ring(V), rank(V)); check = false)

################################################################################
#
#  Gram matrix of generators
#
################################################################################

@doc raw"""
    gram_matrix_of_generators(L::AbstractLat; minimal::Bool = false) -> MatElem

Return the Gram matrix of a generating set of the lattice `L`.

If `minimal == true`, then a minimal generating set is used. Note that computing
minimal generators is expensive.
"""
function gram_matrix_of_generators(L::AbstractLat; minimal::Bool = false)
  m = gens(L; minimal)
  M = matrix(nf(base_ring(L)), m)
  return gram_matrix(ambient_space(L), M)
end

################################################################################
#
#  Discriminant
#
################################################################################

@doc raw"""
    discriminant(L::AbstractLat) -> AbsSimpleNumFieldOrderFractionalIdeal

Return the discriminant of the lattice `L`, that is, the generalized index ideal
$[L^\# : L]$.
"""
function discriminant(L::AbstractLat)
  d = det(gram_matrix_of_rational_span(L))
  v = involution(L)
  C = coefficient_ideals(L)
  I = prod(C; init = one(base_field(L))*base_ring(L))
  return d * I * v(I)
end

################################################################################
#
#  Rational (local) isometry
#
################################################################################

@doc raw"""
    hasse_invariant(L::AbstractLat, p::Union{InfPlc, AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}}) -> Int

Return the Hasse invariant of the rational span of the lattice `L` at the place `p`.
The lattice must be quadratic.
"""
hasse_invariant(L::AbstractLat, p)

@doc raw"""
    witt_invariant(L::AbstractLat, p::Union{InfPlc, AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}}) -> Int

Return the Witt invariant of the rational span of the lattice `L` at the place `p`.
The lattice must be quadratic.
"""
witt_invariant(L::AbstractLat, p)

################################################################################
#
#  Rational isometry
#
################################################################################

@doc raw"""
    is_rationally_isometric(L::AbstractLat, M::AbstractLat, p::Union{InfPlc, AbsNumFieldOrderIdeal})
                                                                         -> Bool

Return whether the rational spans of the lattices `L` and `M` are isometric over
the completion at the place `p`.
"""
is_rationally_isometric(::AbstractLat, ::AbstractLat, ::AbsNumFieldOrderIdeal)

function is_rationally_isometric(L::AbstractLat, M::AbstractLat, p::AbsNumFieldOrderIdeal)
  return is_isometric(rational_span(L), rational_span(M), p)
end

function is_rationally_isometric(L::AbstractLat, M::AbstractLat, p::InfPlc)
  return is_isometric(rational_span(L), rational_span(M), p)
end

@doc raw"""
    is_rationally_isometric(L::AbstractLat, M::AbstractLat) -> Bool

Return whether the rational spans of the lattices `L` and `M` are isometric.
"""
function is_rationally_isometric(L::AbstractLat, M::AbstractLat)
  return is_isometric(rational_span(L), rational_span(M))
end

################################################################################
#
#  Definiteness
#
################################################################################

@doc raw"""
    is_positive_definite(L::AbstractLat) -> Bool

Return whether the rational span of the lattice `L` is positive definite.
"""
is_positive_definite(L::AbstractLat) = is_positive_definite(rational_span(L))

@doc raw"""
    is_negative_definite(L::AbstractLat) -> Bool

Return whether the rational span of the lattice `L` is negative definite.
"""
is_negative_definite(L::AbstractLat) = is_negative_definite(rational_span(L))

@doc raw"""
    is_definite(L::AbstractLat) -> Bool

Return whether the rational span of the lattice `L` is definite.
"""
@attr Bool is_definite(L::AbstractLat) = is_definite(rational_span(L))

@doc raw"""
    is_indefinite(L::AbstractLat) -> Bool

Return whether the lattice `L` is indefinite.
"""
is_indefinite(L::AbstractLat) = is_indefinite(rational_span(L))

@doc raw"""
    can_scale_totally_positive(L::AbstractLat) -> Bool, NumFieldElem

Return whether there is a totally positive rescaled lattice of the lattice `L`.
If so, the second returned value is an element $a$ such that $L^a$ is totally positive.
"""
function can_scale_totally_positive(L::AbstractLat)
  a = _isdefinite(rational_span(L))
  if iszero(a)
    return false, a
  else
    return true, a
  end
end

################################################################################
#
#  Addition
#
################################################################################

# Some of these assertions can be relaxed, in particular in the scaling

@doc raw"""
    +(L::AbstractLat, M::AbstractLat) -> AbstractLat

Return the sum of the lattices `L` and `M`.

The lattices `L` and `M` must have the same ambient space.
"""
Base.:(+)(::AbstractLat, ::AbstractLat)

function Base.:(+)(L::T, M::T) where {T <: AbstractLat}
  @assert has_ambient_space(L) && has_ambient_space(M)
  @assert ambient_space(L) === ambient_space(M)
  V = ambient_space(L)
  fr = nrows(pseudo_matrix(L)) == dim(V) || nrows(pseudo_matrix(M)) == dim(V)
  m = _sum_modules(L, pseudo_matrix(L), pseudo_matrix(M), fr)
  return lattice_in_same_ambient_space(L, m)
end

################################################################################
#
#  Intersection
#
################################################################################

@doc raw"""
    intersect(L::AbstractLat, M::AbstractLat) -> AbstractLat

Return the intersection of the lattices `L` and `M`.

The lattices `L` and `M` must have the same ambient space.
"""
intersect(::AbstractLat, ::AbstractLat)

function intersect(L::T, M::T) where T <: AbstractLat
  @assert has_ambient_space(L) && has_ambient_space(M)
  @req ambient_space(L) === ambient_space(M) "Lattices must be in the same ambient space"
  V = ambient_space(L)
  fr = nrows(pseudo_matrix(L)) == dim(V) && nrows(pseudo_matrix(M)) == dim(V)
  if !fr
    return _intersect_via_restriction_of_scalars(L, M)
  end
  m = _intersect_modules(L, pseudo_matrix(L), pseudo_matrix(M), fr)
  return lattice_in_same_ambient_space(L, m)
end

function _intersect_via_restriction_of_scalars(L::AbstractLat, M::AbstractLat)
  @assert has_ambient_space(L) && has_ambient_space(M)
  @assert ambient_space(L) === ambient_space(M)
  @assert !(L isa ZZLat)
  Lres, f = restrict_scalars_with_map(L, QQ)
  Mres = restrict_scalars(M, f)
  Nres = intersect(Lres, Mres)
  Bres = basis_matrix(Nres)
  gens = [f(vec(collect(Bres[i,:]))) for i in 1:nrows(Bres)]
  return lattice(ambient_space(L), gens)
end

################################################################################
#
#  Scalar multiplication
#
################################################################################

@doc raw"""
    *(a::NumFieldElem, L::AbstractLat) -> AbstractLat

Return the lattice $aL$ inside the ambient space of the lattice `L`.
"""
function Base.:(*)(a::NumFieldElem, L::AbstractLat)
  @assert has_ambient_space(L)
  O = maximal_order(parent(a))
  m = _module_scale_ideal(a*O, pseudo_matrix(L))
  return lattice_in_same_ambient_space(L, m)
end

function Base.:(*)(L::QuadLat, a)
  return a * L
end

@doc raw"""
    *(a::NumFieldOrderIdeal, L::AbstractLat) -> AbstractLat

Return the lattice $aL$ inside the ambient space of the lattice `L`.
"""
Base.:(*)(::NumFieldOrderIdeal, ::AbstractLat)

function Base.:(*)(a::Union{RelNumFieldOrderIdeal, AbsNumFieldOrderIdeal}, L::AbstractLat)
  @assert has_ambient_space(L)
  m = _module_scale_ideal(a, pseudo_matrix(L))
  return lattice_in_same_ambient_space(L, m)
end

@doc raw"""
    *(a::NumFieldOrderFractionalIdeal, L::AbstractLat) -> AbstractLat

Return the lattice $aL$ inside the ambient space of the lattice `L`.
"""
Base.:(*)(::NumFieldOrderFractionalIdeal, ::AbstractLat)

function Base.:(*)(a::Union{RelNumFieldOrderFractionalIdeal, AbsNumFieldOrderFractionalIdeal}, L::AbstractLat)
  @assert has_ambient_space(L)
  m = _module_scale_ideal(a, pseudo_matrix(L))
  return lattice_in_same_ambient_space(L, m)
end

################################################################################
#
#  Absolute basis
#
################################################################################

@doc raw"""
    absolute_basis(L::AbstractLat) -> Vector

Return a $\mathbf{Z}$-basis of the lattice `L`.
"""
function absolute_basis(L::AbstractLat)
  pb = pseudo_basis(L)
  z = Vector{Vector{elem_type(base_field(L))}}()
  for (v, a) in pb
    for w in absolute_basis(a)
      push!(z, w .* v)
    end
  end
  @assert length(z) == absolute_degree(base_field(L)) * rank(L)
  return z
end

################################################################################
#
#  Absolute basis matrix
#
################################################################################

@doc raw"""
    absolute_basis_matrix(L::AbstractLat) -> MatElem

Return a $\mathbf{Z}$-basis matrix of the lattice `L`.
"""
function absolute_basis_matrix(L::AbstractLat)
  pb = pseudo_basis(L)
  E = base_field(L)
  c = ncols(matrix(pseudo_matrix(L)))
  z = zero_matrix(E, rank(L) * absolute_degree(E), c)
  k = 1
  for (v, a) in pb
    for w in absolute_basis(a)
      for j in 1:c
        z[k, j] = w * v[j]
      end
      k += 1
    end
  end
  return z
end

################################################################################
#
#  Norm
#
################################################################################

@doc raw"""
    norm(L::AbstractLat) -> AbsNumFieldOrderFractionalIdeal

Return the norm of the lattice `L`. This is a fractional ideal of the fixed field
of `L`.
"""
norm(::AbstractLat)

################################################################################
#
#  Scale
#
################################################################################

@doc raw"""
    scale(L::AbstractLat) -> AbsSimpleNumFieldOrderFractionalIdeal

Return the scale of the lattice `L`.
"""
scale(L::AbstractLat)

################################################################################
#
#  Rescale
#
################################################################################

@doc raw"""
    rescale(L::AbstractLat, a::NumFieldElem) -> AbstractLat

Return the rescaled lattice $L^a$. Note that this has a different ambient
space than the lattice `L`.
"""
rescale(::AbstractLat, ::NumFieldElem; cached=true)

Base.:(^)(L::AbstractLat, a::RingElement) = rescale(L, a; cached=false)

################################################################################
#
#  Is integral
#
################################################################################

@doc raw"""
    is_integral(L::AbstractLat) -> Bool

Return whether the lattice `L` is integral.
"""
function is_integral(L::AbstractLat)
  return is_integral(scale(L))
end

################################################################################
#
#  Dual lattice
#
################################################################################

@doc raw"""
    dual(L::AbstractLat) -> AbstractLat

Return the dual lattice of the lattice `L`.
"""
dual(::AbstractLat)

################################################################################
#
#  Volume
#
################################################################################

@doc raw"""
    volume(L::AbstractLat) -> AbsSimpleNumFieldOrderFractionalIdeal

Return the volume of the lattice `L`.
"""
function volume(L::AbstractLat)
  return discriminant(L)
end

################################################################################
#
#  Modularity
#
################################################################################

@doc raw"""
    is_modular(L::AbstractLat) -> Bool, AbsSimpleNumFieldOrderFractionalIdeal

Return whether the lattice `L` is modular. In this case, the second returned value
is a fractional ideal $\mathfrak a$ of the base algebra of `L` such that
$\mathfrak a L^\# = L$, where $L^\#$ is the dual of `L`.
"""
function is_modular(L::AbstractLat)
  a = scale(L)
  if volume(L) == a^rank(L)
    return true, a
  else
    return false, a
  end
end

@doc raw"""
    is_modular(L::AbstractLat, p) -> Bool, Int

Return whether the completion $L_{p}$ of the lattice `L` at the prime ideal or
integer `p` is modular. If it is the case the second returned value is an
integer `v` such that $L_{p}$ is $p^v$-modular.
"""
is_modular(::AbstractLat, p)

function is_modular(L::AbstractLat{<: NumField}, p)
  a = scale(L)
  if base_ring(L) == order(p)
    v = valuation(a, p)
    if v * rank(L) == valuation(volume(L), p)
      return true, v
    else
      return false, 0
    end
  else
    @assert base_ring(base_ring(L)) == order(p)
    q = prime_decomposition(base_ring(L), p)[1][1]
    v = valuation(a, q)
    if v * rank(L) == valuation(volume(L), q)
      return true, v
    else
      return false, 0
    end
  end
end

################################################################################
#
#  Local basis matrix
#
################################################################################

@doc raw"""
    local_basis_matrix(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}; type = :any) -> MatElem

Given a prime ideal `p` and a lattice `L`, return a basis matrix of a lattice
`M` such that $M_{p} = L_{p}$. Note that if `p` is an ideal in the base ring of
`L`, the completions are taken at the minimum of `p` (which is an ideal in the
base ring of the order of `p`).

- If `type == :submodule`, the lattice `M` will be a sublattice of `L`.
- If `type == :supermodule`, the lattice `M` will be a superlattice of `L`.
- If `type == :any`, there may not be any containment relation between `M` and
  `L`.
"""
function local_basis_matrix(L::AbstractLat, p; type::Symbol = :any)
  R = base_ring(L)
  S = order(p)
  if R === S
    return local_basis_matrix(L, minimum(p), type = type)
    #if type == :any
    #  return _local_basis_matrix(pseudo_matrix(L), p)
    #elseif type == :submodule
    #  return _local_basis_submodule_matrix(pseudo_matrix(L), p)
    #elseif type == :supermodule
    #  return _local_basis_supermodule_matrix(pseudo_matrix(L), p)
    #else
    #  error("""Invalid :type keyword :$(type).
    #           Must be either :any, :submodule, or :supermodule""")
    #end
  elseif S === base_ring(R)
    if type == :any
      return _local_basis_matrix_prime_below(pseudo_matrix(L), p)
    elseif type == :submodule
      return _local_basis_matrix_prime_below_submodule(pseudo_matrix(L), p)
    elseif type == :supermodule
      throw(NotImplemented())
    else
      error("""Invalid :type keyword :$(type).
               Must be either :any, :submodule, or :supermodule""")
    end
  else
    error("Something wrong")
  end
end

################################################################################
#
#  Jordan decomposition
#
################################################################################

@doc raw"""
    jordan_decomposition(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem})
                                -> Vector{MatElem}, Vector{MatElem}, Vector{Int}

Return a Jordan decomposition of the completion of the lattice `L` at a prime
ideal `p`.

The returned value consists of three lists $(M_i)_i$, $(G_i)_i$ and $(s_i)_i$ of
the same length $r$. The completions of the row spans of the matrices $M_i$
yield a Jordan decomposition of $L_{p}$ into modular sublattices
$L_i$ with Gram matrices $G_i$ and scale of $p$-adic valuation $s_i$.
"""
jordan_decomposition(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem})

################################################################################
#
#  Local isometry
#
################################################################################

@doc raw"""
    is_locally_isometric(L::AbstractLat, M::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}) -> Bool

Return whether the completions of the lattices `L` and `M` at the prime ideal
`p` are isometric.
"""
is_locally_isometric(::AbstractLat, ::AbstractLat, ::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem})

################################################################################
#
#  Isotropy
#
################################################################################

@doc raw"""
    is_isotropic(L::AbstractLat, p::Union{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, InfPlc}) -> Bool

Return whether the completion of the lattice `L` at the place `p` is
isotropic.
"""
is_isotropic(L::AbstractLat, p) = is_isotropic(rational_span(L), p)

################################################################################
#
#  Restrict scalars
#
################################################################################

@doc raw"""
    restrict_scalars(L::AbstractLat, K::QQField,
                                     alpha::FieldElem = one(base_field(L))) -> ZZLat

Given a lattice `L` in a space $(V, \Phi)$, return the $\mathcal O_K$-lattice
obtained by restricting the scalars of $(V, \alpha\Phi)$ to the number field `K`.
The rescaling factor $\alpha$ is set to 1 by default.

Note that for now one can only restrict scalars to $\mathbb Q$.
"""
function restrict_scalars(L::AbstractLat, K::QQField,
                                          alpha::FieldElem = one(base_field(L)))
  V = ambient_space(L)
  Vabs, f = restrict_scalars(V, K, alpha)
  Babs = absolute_basis(L)
  Mabs = zero_matrix(QQ, length(Babs), rank(Vabs))
  for i in 1:length(Babs)
    v = f\(Babs[i])
    for j in 1:length(v)
      Mabs[i, j] = v[j]
    end
  end
  return ZZLat(Vabs, Mabs)
end

@doc raw"""
    restrict_scalars_with_map(L::AbstractLat, K::QQField,
                                              alpha::FieldElem = one(base_field(L)))
                                                        -> Tuple{ZZLat, AbstractSpaceRes}

Given a lattice `L` in a space $(V, \Phi)$, return the $\mathcal O_K$-lattice
obtained by restricting the scalars of $(V, \alpha\Phi)$ to the number field `K`,
together with the map `f` for extending scalars back.
The rescaling factor $\alpha$ is set to 1 by default.

Note that for now one can only restrict scalars to $\mathbb Q$.
"""
function restrict_scalars_with_map(L::AbstractLat, K::QQField,
                                                   alpha::FieldElem = one(base_field(L)))
  V = ambient_space(L)
  Vabs, f = restrict_scalars(V, K, alpha)
  Babs = absolute_basis(L)
  Mabs = zero_matrix(QQ, length(Babs), rank(Vabs))
  for i in 1:length(Babs)
    v = f\(Babs[i])
    for j in 1:length(v)
      Mabs[i, j] = v[j]
    end
  end
  return ZZLat(Vabs, Mabs), f
end

@doc raw"""
    restrict_scalars(L::AbstractLat, f::AbstractSpaceRes) -> ZZLat

Given a lattice `L` in a space $(V, \Phi)$ and a map `f` for restricting the
scalars of $(V, \alpha\Phi)$ to a number field `K`, where $\alpha$ is in the
base algebra of `L`, return the associated $\mathcal O_K$-lattice obtained from
`L` with respect to `f`.

Note that for now one can only restrict scalars to $\mathbb Q$.
"""
function restrict_scalars(L::AbstractLat, f::AbstractSpaceRes)
  @req ambient_space(L) === codomain(f) "Incompatible arguments: ambient space of L must be the same as the codomain of f"
  Vabs = domain(f)
  Babs = absolute_basis(L)
  Mabs = zero_matrix(QQ, length(Babs), rank(Vabs))
  for i in 1:length(Babs)
    v = f\(Babs[i])
    for j in 1:length(v)
      Mabs[i, j] = v[j]
    end
  end
  return ZZLat(Vabs, Mabs)
end

################################################################################
#
#  Trace equivalence
#
################################################################################

# TODO: add jldoctest
@doc raw"""
    trace_lattice_with_isometry(H::AbstractLat{T};
                                alpha::FieldElem = one(base_field(H)),
                                beta::FieldElem = gen(base_field(H)),
                                order::Integer = 2) where T  -> ZZLat, QQMatrix

Given a lattice `H` which is either:

   - a $\mathbb Z$-lattice (i.e. of type `ZZLat`);
   - a hermitian lattice over a CM-extension $E/K$, where $E/\mathbb{Q}$ is defined
     by an irreducible monic polynomial $p$ with $p(0) = 1$

return the pair $(L, f)$ where $L$ is a $\mathbb{Z}$-lattice obtained as the trace
lattice of $H$ [`restrict_scalars(::AbstractLat)`](@ref)) and $f$ is an isometry
of $L$ given by:

   - the identity if $H$ is a `ZZLat` and `order == 1`;
   - the opposite of the identity if $H$ is a `ZZLat` and `order == 2`;
   - given by the multiplication by an element `beta` of norm 1 in $E$
     otherwise.

Note that the optional argument `order` has no effect if `H` is not a
$\mathbb Z$-lattice.

The choice of `alpha` corresponds to the choice of a rescaling of the form on $H$
for the trace construction using [`restrict_scalars`](@ref).

The choice of `beta` corresponds to the choice of an element of norm 1 in the
base field of $H$, in the hermitian case, used to construct the isometry `f`.

Note that the isometry `f` computed is given by its action on the ambient space of the
trace lattice of `H`.
"""
function trace_lattice_with_isometry(H::AbstractLat{T}; alpha::FieldElem = one(base_field(H)),
                                                        beta::FieldElem = gen(base_field(H)),
                                                        order::Integer = 2) where T

  return trace_lattice_with_isometry_and_transfer_data(H; alpha, beta, order)[1:2]
end

# TODO: add jldoctest
@doc raw"""
    trace_lattice_with_isometry_and_transfer_data(H::AbstractLat{T};
                                                  alpha::FieldElem = one(base_field(H)),
                                                  beta::FieldElem = gen(base_field(H)),
                                                  order::Integer = 2) where T
                                                       -> ZZLat, QQMatrix, AbstractSpaceRes

Return the trace lattice of `H` together with the associated isometry corresponding
to multiplication by `beta` (see [`trace_lattice(::AbstractLat)`](@ref)) and with
the map of change of scalars associated to the underlying trace construction.
"""
function trace_lattice_with_isometry_and_transfer_data(H::AbstractLat{T}; alpha::FieldElem = one(base_field(H)),
                                                                          beta::FieldElem = gen(base_field(H)),
                                                                          order::Integer = 2, check::Bool=true) where T
  E = base_field(H)

  # We only consider full rank lattices for simplicity
  @req degree(H) == rank(H) "Lattice must be of full rank"
  @req parent(beta) === E "beta must be an element of the base algebra of H"
  if check
    @req (beta == QQ(1) || norm(beta) == 1) "beta must be of norm 1"
  end
  @req !is_zero(alpha) "alpha must be non zero"

  n = degree(H)

  if E == QQ
    @req order in [1,2] "For ZZLat the order must be 1 or 2"
    V = ambient_space(H)
    if order == 1
      f = identity_matrix(E, n)
    else
      f = -identity_matrix(E, n)
    end
    return H, f, AbstractSpaceRes(V, V, identity_matrix(E, n), identity_matrix(E, n))
  end

  @req H isa HermLat "H must be hermitian or defined over the integers"
  #@req maximal_order(E) == equation_order(E) "Equation order and maximal order must coincide"

  # This function perform the trace construction on the level of the
  # ambient spaces - we just need to transport the lattice
  Lres, res = restrict_scalars_with_map(H, QQ, alpha)

  # This will correspond to multiplication by beta along the transfer
  iso = zero_matrix(QQ, 0, degree(Lres))

  v = zero_matrix(QQ, 1, degree(Lres))

  for i in 1:degree(Lres)
    v[i] = one(QQ)
    v2 = res(v)
    v2 = beta.*v2
    v3 = (res\v2)
    iso = vcat(iso, matrix(QQ, 1, length(v3), v3))::QQMatrix
    v[i] = zero(QQ)
  end

  @hassert :Lattice 2 iso*gram_matrix(ambient_space(Lres))*transpose(iso) == gram_matrix(ambient_space(Lres))

  return Lres, iso, res
end

# TODO: add jldoctest
@doc raw"""
    trace_lattice_with_isometry(H::HermLat, res::AbstractSpaceRes) where T
                                                       -> ZZLat, QQMatrix, AbstractSpaceRes

Return the trace lattice of `H` together with the associated isometry (see
[`trace_lattice(::AbstractLat)`](@ref)) with respect to the given map of change of scalars
`res`.
"""
function trace_lattice_with_isometry(H::HermLat, res::AbstractSpaceRes; beta::FieldElem = gen(base_field(H)))
  E = base_field(H)

  @req codomain(res) === ambient_space(H) "f must be a map of restriction of scalars associated to the ambient space of H"
  @req degree(H) == rank(H) "Lattice must be of full rank"
  @req parent(beta) === E "beta must be an element of the base algebra of H"
  @req (beta == QQ(1) || norm(beta) == 1) "beta must be of norm 1"

  @req maximal_order(E) == equation_order(E) "Equation order and maximal order must coincide"

  Lres = restrict_scalars(H, res)

  iso = zero_matrix(QQ, 0, degree(Lres))

  v = zero_matrix(QQ, 1, degree(Lres))

  for i in 1:degree(Lres)
    v[i] = one(QQ)
    v2 = res(v)
    v2 = beta.*v2
    v3 = (res\v2)
    iso = vcat(iso, matrix(QQ, 1, length(v3), v3))::QQMatrix
    v[i] = zero(QQ)
  end

  @hassert :Lattice 2 iso*gram_matrix(ambient_space(Lres))*transpose(iso) == gram_matrix(ambient_space(Lres))

  return Lres, iso
end

# If the minpoly of f is irreducible, return a basis of the QQ-vector space
# on which f acts such that, after extension of scalars to a vector space
# over the parent of b, the associated f-action is given by multiplication
# by b. This function requires f to be invertible, b to be have norm 1,
# b and f must have the same (absolute) minimal polynomial and the number
# of rows of f should be divisible by the absolute degree of the parent of b
#
# Here _mb is the asolute multiplication matrix of b and mb is a block diagonal
# matrix consisting of an appropriate number of copies of _mb
function _admissible_basis(f::QQMatrix, _mb::QQMatrix, mb::QQMatrix)
  # we look for a basis on which f acts blockwise
  # as multiplication by b along extension of scalars
  bca = Hecke._basis_of_commutator_algebra(f, _mb)
  @assert !is_empty(bca)

  # l will be our new basis, it is made of several blocks,
  # m blocks to be exact.
  l = zero_matrix(QQ, 0, ncols(f))
  while rank(l) != ncols(f)
    _m = popfirst!(bca)
    _l = vcat(l, _m)
    if rank(_l) > rank(l)
      l = _l
    end
  end

  @assert det(l) != 0
  @assert l*f == mb*l
  return l
end

#TODO: add jldoctest
@doc raw"""
    hermitian_structure(L::ZZLat, f::QQMatrix; check::Bool = true
                                               ambient_representation::Bool = true)
                                                                     -> HermLat

Given a $\mathbb{Z}$-lattice `L` together with an isometry `f` with irreducible minimal polynomial,
return the associated hermitian structure on `(L, f)`.

Note that `f` must be of infinite order or of order at least 3. In which case, the rank of the lattice `L`
should be divisible by the degree of the minimal polynomial of `f`.

If `L` is not of full rank, then the associated map of change of scalars is defined on the rational
span of `L` (see [`rational_span(::ZZLat)`](@ref)), since only the action on the rational span of the lattice
matters for the trace equivalence. If `L` is of full rank, we use its ambient space as rational span since both
are isometric (see [`ambient_space(::ZZLat)`](@ref))

If `ambient_representation` is set to true, then the isometry `f` is seen as an isometry of the ambient space of `L`.
If `check == true`, then the function checks whether the minimal polynomial of the action of `f` on the rational
span of `L` is irreducible.
"""
function hermitian_structure(L::ZZLat, f::QQMatrix; check::Bool = true,
                                                    ambient_representation::Bool = true,
                                                    res::Union{Nothing, AbstractSpaceRes} = nothing,
                                                    E::Union{Nothing, RelSimpleNumField} = nothing)

  return hermitian_structure_with_transfer_data(L, f; check, ambient_representation, res, E)[1]
end

# TODO: add jldoctest
@doc raw"""
    hermitian_structure_with_transfer_data(L::ZZLat, f::QQMatrix; check::Bool = true,
                                                                  ambient_representation::Bool = true)
                                                                              -> HermLat, AbstractSpaceRes

Given a $\mathbb{Z}$-lattice `L` together with an isometry `f` with irreducible minimal polynomial,
return the associated hermitian structure on `(L, f)` together with the map of change of scalars.

Note that `f` must be of infinite order or of order at least 3. In which case, the rank of the lattice `L`
should be divisible by the degree of the minimal polynomial of `f`.

If `L` is not of full rank, then the associated map of change of scalars is defined on the rational
span of `L` (see [`rational_span(::ZZLat)`](@ref)), since only the action on the rational span of the lattice
matters for the trace equivalence. If `L` is of full rank, we use its ambient space as rational span since both
are isometric (see [`ambient_space(::ZZLat)`](@ref))

If `ambient_representation` is set to true, then the isometry `f` is seen as an isometry of the ambient space of `L`.
If `check == true`, then the function checks whether the minimal polynomial of the action of `f` on the rational
span of `L` is irreducible.
"""
function hermitian_structure_with_transfer_data(_L::ZZLat, f::QQMatrix; check::Bool = true,
                                                                        ambient_representation::Bool = true,
                                                                        res::Union{Nothing, AbstractSpaceRes} = nothing,
                                                                        E::Union{Nothing, RelSimpleNumField} = nothing)

  # Since the minimal polynomial of f might not be irreducible, but the one
  # of its restriction to _L is, we are only concerned about _L inside
  # its rational span. So if _L is not of full rank, we consider its
  # "full rank version". Otherwise, we keep it as is and consider f as
  # acting on the ambient space (which is isometric to the rational span of _L)
  if rank(_L) != degree(_L)
    L = integer_lattice(;gram = gram_matrix(_L))
    if ambient_representation
      ok, f = can_solve_with_solution(basis_matrix(_L), basis_matrix(_L)*f; side=:left)
      @req ok "Isometry does not restrict to L"
    end
  else
    L = _L
    if !ambient_representation
      B = basis_matrix(_L)
      f = inv(B)*f*B
    end
  end

  n = multiplicative_order(f)

  mpf = minpoly(f)
  n2 = degree(mpf)

  @req !is_finite(n) || n > 2 "Isometry must have infinite order or order bigger than 2"

  if check
    gram = gram_matrix(ambient_space(L))
    @req is_irreducible(mpf) "The minimal polynomial of f must be irreducible"
    @req f*gram*transpose(f) == gram "f does not define an isometry of the space of L"
    @req is_divisible_by(rank(L), n2) "The degree of the minimal polynomial of f must divide the rank of L"
  end

  # for regular users, `res` and `E` will always be `nothing`
  if res !== nothing
    @assert domain(res) === ambient_space(L)
    b = gen(base_ring(codomain(res)))
  elseif E === nothing
    if is_finite(n)
      E, b = cyclotomic_field_as_cm_extension(n; cached=false)
    else
      Etemp, btemp = number_field(mpf)
      K, a = number_field(minpoly(btemp + inv(btemp)), "a"; cached=false)
      Kt, t = K["t"]
      E, b = number_field(t^2-a*t+1, "b"; cached=false)
    end
  else
    @req degree(E) == 2 "E must be a degree 2 extension of a number field"
    b = gen(E)
    chi = absolute_minpoly(b)
    R = parent(chi)
    @req minpoly(R, f) == chi "The absolute defining polynomial of E should be the same as the minimal polynomial of f"
  end

  m = divexact(rank(L), n2)
  _mb = absolute_representation_matrix(b)
  mb = block_diagonal_matrix([_mb for j in 1:m])

  # regular users should not have to care about this.
  # If res is specified and f is compatible, in the sense of
  # "_admissible_basis", then we transfer the lattice along this map
  if res !== nothing
    W = codomain(res)
    l = res.btop
    @assert l*f == mb*l
    BL = basis_matrix(L)
    gene = Vector{elem_type(base_ring(W))}[res(BL[i, :]) for i in 1:degree(L)]
    Lh = lattice(W, gene)
    return Lh, res
  end

  # here we get an "admissible basis", i.e. a nice basis on which
  # f acts as multiplication by b after extending scalars
  l = _admissible_basis(f, _mb, mb)

  # we construct the gram matrix of the hermitian space in which to extend the scalars.
  # For this we change the basis of the ambient space/rational span of L and
  # we use the transfer formula to revert the trace construction (this is
  # where we actually need a basis on which the isometry is given by multiplication
  # by `b`.
  gram = zero_matrix(E, m, m)
  s = involution(E)
  G = l*gram_matrix(ambient_space(L))*transpose(l)
  bs = absolute_basis(E)
  trace_mat = zero_matrix(QQ, n2, n2)
  for i in 1:n2
    for j in 0:n2-1
      trace_mat[i, j+1] = trace(b^j*bs[i], QQ)
    end
  end

  for i=1:m
    for j=1:m
      a = reduce(hcat, view(mb^k, 1+(i-1)*n2:1+(i-1)*n2, :)*view(G, :, 1+(j-1)*n2:1+(j-1)*n2) for k in 0:n2-1)
      co = solve(trace_mat, a; side = :left)
      gram[i,j] = only(co*bs)
    end
  end

  @assert transpose(map_entries(s, gram)) == gram

  W = hermitian_space(E, gram; cached=false)

  # we create the map for extending/restricting scalars
  # considering our "nice" basis keeping track of the action of the isometry
  # on the ambient space. This will be needed for the hermitian Miranda-Morrison
  # theory.
  res = AbstractSpaceRes(ambient_space(L), W, l, identity_matrix(E, m))

  # once we have the map between the ambient spaces, it just remain to transfer
  # the lattice
  BL = basis_matrix(L)
  gene = Vector{elem_type(E)}[res(BL[i, :]) for i in 1:degree(L)]

  Lh = lattice(W, gene)
  return Lh, res
end

################################################################################
#
#  Automorphism group
#
################################################################################

# Determine the gram matrices of the bilinear forms
# V x V -> Q, (x, y) -> Tr_K/Q(a*B(x, y))
# with respect to an absolute basis of L, for all a in generators.
function Zforms(L::AbstractLat{<: NumField}, generators)
  return _Zforms(L, generators)
end

function Zforms(L::AbstractLat{<: NumField})
  E = base_ring(ambient_space(L))
  if degree(E) > 1
    generators = elem_type(E)[E(1), absolute_primitive_element(E)]
  else
    generators = elem_type(E)[E(1)]
  end
  return _Zforms(L, generators)
end

function _Zforms(L::AbstractLat{<: NumField}, generators::Vector)
  V = ambient_space(L)
  E = base_ring(V)
  Babs = absolute_basis(L)
  Babsmat = matrix(E, Babs)
  forms = ZZMatrix[]
  scalars = QQFieldElem[]
  for b in generators
    Vres, VresToV = restrict_scalars(V, QQ, b)
    G = gram_matrix(Vres, map(t -> preimage(VresToV, t), Babs))
    d = denominator(G)
    Gint = change_base_ring(ZZ, d * G)
    c = content(Gint)
    G = divexact(Gint, c)
    push!(forms, G)
    push!(scalars, d//c)
  end
  return forms, scalars, Babsmat, generators
end

# Compute the automorphism group of the lattice
# per default, the are given with respect to the basis of the ambient space
# if ambient_representation = true, they are given with respect to the coordinate
# space/ambient space
function assert_has_automorphisms(L::AbstractLat{<: NumField}; redo::Bool = false, depth::Int = -1, bacher_depth::Int = 0,
                                  algorithm::Symbol = :plesken_souvignier)
  @req algorithm in (:partition_backtrack, :plesken_souvignier) "Unknown algorithm"

  if !redo && isdefined(L, :automorphism_group_generators)
    return nothing
  end

  gens, order = _automorphisms_of_trace_forms(L, []; depth, bacher_depth, algorithm)
  L.automorphism_group_generators = gens
  L.automorphism_group_order = order
  return nothing
end

# The two trace forms attached to 1 and a primitive element enforce linearity
# over the number field. For such maps, preserving Tr(F) is equivalent to
# preserving F, by nondegeneracy of the trace pairing. See [PS97], Section 9(3).
function _automorphisms_of_trace_forms(L::AbstractLat{<: NumField}, F::Vector;
                                      depth::Int, bacher_depth::Int,
                                      algorithm::Symbol)
  E = base_ring(ambient_space(L))

  if rank(L) == 0
    return [identity_matrix(E, 0)], one(ZZ)
  end

  ZgramL, scalarsL, BabsmatL, generatorsL = Zforms(L)
  @assert isone(generatorsL[1])

  # So the first one is either positive definite or negative definite
  # Make it positive definite. This does not change the automorphisms.
  if ZgramL[1][1, 1] < 0
    ZgramL[1] = -ZgramL[1]
  end

  BmatL = basis_matrix_of_rational_span(L)
  b1, s1 = can_solve_with_solution(BabsmatL, BmatL; side = :left)
  b2, s2 = can_solve_with_solution(BmatL, BabsmatL; side = :left)
  @assert b1 && b2
  if !isempty(F)
    append!(ZgramL, _integral_forms(_Zforms_of_forms(F, s2, involution(L))))
  end

  gens, order = _automorphisms_of_forms(ZgramL; depth, bacher_depth, algorithm)
  t_gens = typeof(BmatL)[s1 * change_base_ring(E, g) * s2 for g in gens]

  G = gram_matrix_of_rational_span(L)
  @hassert :Lattice 1 all(g * G * _map(transpose(g), involution(L)) == G
                            for g in t_gens)

  pm = pseudo_matrix(L)
  CI = coefficient_ideals(pm)

  for g in t_gens
    @hassert :Lattice 1 all(g[i, j] in CI[j] * inv(CI[i])
                              for i in 1:nrows(g), j in 1:nrows(g))
  end

  return t_gens, order
end

################################################################################
#
#  Automorphism group generators
#
################################################################################

@doc raw"""
    automorphism_group_generators(L::AbstractLat; ambient_representation::Bool = true,
                                                  depth::Int = -1, bacher_depth::Int = 0)
                                                          -> Vector{MatElem}

Given a definite lattice `L`, return generators for the automorphism group of `L`.
If `ambient_representation == true` (the default), the transformations are represented
with respect to the ambient space of `L`. Otherwise, the transformations are represented
with respect to the (pseudo-)basis of `L`.

Setting the parameters `depth` and `bacher_depth` to a positive value may improve
performance. If set to `-1` (default), the used value of `depth` is chosen
heuristically depending on the rank of `L`. By default, `bacher_depth` is set to `0`.
"""
automorphism_group_generators(L::AbstractLat; ambient_representation::Bool = true, depth::Int = -1, bacher_depth::Int = 0)

function automorphism_group_generators(L::AbstractLat; ambient_representation::Bool = true, check = false, depth::Int = -1, bacher_depth::Int = 0, kwargs...)

  assert_has_automorphisms(L; depth, bacher_depth, kwargs...)

  gens = L.automorphism_group_generators

  if !ambient_representation
    if check
      Grel = gram_matrix(rational_span(L))
      for g in gens
        @assert g * Grel * _map(transpose(g), involution(L)) == Grel
      end
    end
    return copy(gens)
  else
    return _automorphisms_in_ambient_space(L, gens)
  end
end

# Extend the action by the identity on the orthogonal complement.
function _automorphisms_in_ambient_space(L::AbstractLat, gens)
  bm = basis_matrix_of_rational_span(L)
  bm2 = orthogonal_complement(ambient_space(L), bm)
  B = vcat(bm2, bm)
  ide = identity_matrix(base_field(L), nrows(bm2))
  gens = [block_diagonal_matrix([ide, g]) for g in gens]
  gens = typeof(bm)[inv(B)*g*B for g in gens]
  @hassert :Lattice 1 begin
    flag = true
    Gamb = gram_matrix(ambient_space(L))
    for g in gens
      if g * Gamb * _map(transpose(g), involution(L)) != Gamb
        flag = false
      end
    end
    flag
  end
  return gens
end

################################################################################
#
#  Automorphism group order
#
################################################################################

@doc raw"""
    automorphism_group_order(L::AbstractLat; depth::Int = -1, bacher_depth::Int = 0) -> Int

Given a definite lattice `L`, return the order of the automorphism group of `L`.

Setting the parameters `depth` and `bacher_depth` to a positive value may improve
performance. If set to `-1` (default), the used value of `depth` is chosen
heuristically depending on the rank of `L`. By default, `bacher_depth` is set to `0`.

The keyword `algorithm` selects the search: `:partition_backtrack`, the
default for integer lattices, or `:plesken_souvignier`, the algorithm of
Plesken and Souvignier [PS97](@cite) and the default for lattices over number
fields. The parameters `depth` and `bacher_depth` only affect the latter.
"""
automorphism_group_order(L::AbstractLat; redo::Bool = false, depth::Int = -1, bacher_depth::Int = 0)

function automorphism_group_order(L::AbstractLat; redo::Bool = false, depth::Int = -1, bacher_depth::Int = 0, kwargs...)
  # In case one sets up the automorphism group order, from external knowledge
  if isdefined(L, :automorphism_group_order)
    return L.automorphism_group_order
  end

  assert_has_automorphisms(L; redo, depth, bacher_depth, kwargs...)
  return L.automorphism_group_order
end

################################################################################
#
#  Isometry
#
################################################################################

@doc raw"""
    is_isometric(L::AbstractLat, M::AbstractLat; depth::Int = -1, bacher_depth::Int = 0) -> Bool

Return whether the lattices `L` and `M` are isometric.

Setting the parameters `depth` and `bacher_depth` to a positive value may improve
performance. If set to `-1` (default), the used value of `depth` is chosen
heuristically depending on the rank of `L`. By default, `bacher_depth` is set to `0`.
"""
function is_isometric(L::AbstractLat, M::AbstractLat; depth::Int = -1, bacher_depth::Int = 0, kwargs...)
  rank(L) == rank(M) || return false
  if rank(L) == 0 || is_definite(L)
    return is_isometric_with_isometry(L, M; depth, bacher_depth, kwargs...)[1]
  end
  genus(L) == genus(M) || return false
  if isone(length(genus_representatives(L)))
    return true
  end
  error("isometry testing for lattices over number fields with several special genera is not yet implemented")
end

@doc raw"""
    is_isometric_with_isometry(L::AbstractLat, M::AbstractLat; ambient_representation::Bool = true
                                                               depth::Int = -1, bacher_depth::Int = 0)
                                                              -> (Bool, MatElem)

Return whether the lattices `L` and `M` are isometric. If this is the case, the
second returned value is an isometry `T` from `L` to `M`.

The isometry is represented with respect to the (pseudo-)bases of `L` and `M`,
that is, $T G_M T^t = G_L$ where $G_M$ and $G_L$ are the Gram matrices of the
(pseudo-)bases of `L` and `M`
respectively.

Setting the parameters `depth` and `bacher_depth` to a positive value may improve
performance. If set to `-1` (default), the used value of `depth` is chosen
heuristically depending on the rank of `L`. By default, `bacher_depth` is set to `0`.

The keyword `algorithm` selects the search: `:partition_backtrack`, the
default for integer lattices, or `:plesken_souvignier`, the algorithm of
Plesken and Souvignier [PS97](@cite) and the default for lattices over number
fields. The parameters `depth` and `bacher_depth` only affect the latter.
"""
is_isometric_with_isometry(L::AbstractLat, M::AbstractLat; depth::Int = -1, bacher_depth::Int = 0) = throw(NotImplemented())


function is_isometric_with_isometry(L::AbstractLat{<: NumField}, M::AbstractLat{<: NumField};
                                    depth::Int = -1, bacher_depth::Int = 0,
                                    algorithm::Symbol = :plesken_souvignier)
  return _isometry_of_trace_forms(L, [], M, []; depth, bacher_depth, algorithm)
end

function _isometry_of_trace_forms(L::AbstractLat{<: NumField}, F::Vector,
                                  M::AbstractLat{<: NumField}, H::Vector;
                                  depth::Int, bacher_depth::Int,
                                  algorithm::Symbol)
  @req algorithm in (:partition_backtrack, :plesken_souvignier) "Unknown algorithm"
  V = ambient_space(L)
  W = ambient_space(M)
  E = base_ring(V)
  @assert base_ring(V) == base_ring(W)
  @assert base_ring(L) == base_ring(M)
  if rank(L) != rank(M)
    return false, zero_matrix(E, 0, 0)
  end
  if rank(L) == 0
    return true, zero_matrix(E, 0, 0)
  end
  definite_L = is_definite(L)
  definite_M = is_definite(M)
  @req definite_L || definite_M "Only implemented for definite lattices"
  if definite_L != definite_M ||
     is_positive_definite(L) != is_positive_definite(M)
    return false, zero_matrix(E, 0, 0)
  end
  ZgramL, scalarsL, BabsmatL, generatorsL = Zforms(L)
  ZgramM, scalarsM, BabsmatM, generatorsM = Zforms(M, generatorsL)
  @assert generatorsL == generatorsM
  if scalarsL != scalarsM
    return false, zero_matrix(E, 0, 0)
  end

  # So the first one is either positive definite or negative definite
  # Make it positive definite. This does not change the automorphisms.
  if ZgramL[1][1, 1] < 0
    ZgramL[1] = -ZgramL[1]
    ZgramM[1] = -ZgramM[1]
  end

  if !isempty(F)
    fl, absL = can_solve_with_solution(basis_matrix_of_rational_span(L),
                                      BabsmatL; side = :left)
    @assert fl
    fl, s2 = can_solve_with_solution(basis_matrix_of_rational_span(M),
                                    BabsmatM; side = :left)
    @assert fl
    FL, FM = _integral_forms(_Zforms_of_forms(F, absL, involution(L)),
                             _Zforms_of_forms(H, s2, involution(M)))
    append!(ZgramL, FL)
    append!(ZgramM, FM)
  end
  b, T = _isometry_of_forms(ZgramL, ZgramM; depth, bacher_depth, algorithm,
                            check_invariants = !isempty(F))

  if b
    fl, s1 = can_solve_with_solution(BabsmatL,
                                    basis_matrix_of_rational_span(L); side = :left)
    @assert fl
    if isempty(F)
      fl, s2 = can_solve_with_solution(basis_matrix_of_rational_span(M),
                                      BabsmatM; side = :left)
      @assert fl
    end
    T = s1 * change_base_ring(E, T) * s2
    @hassert :Lattice 1 T * gram_matrix(rational_span(M)) *
                            _map(transpose(T), involution(L)) ==
                                gram_matrix(rational_span(L))
    return true, T
  else
    return false, zero_matrix(E, 0, 0)
  end
end

################################################################################
#
#  Lattices with additional forms
#
################################################################################

@doc raw"""
    lattice_with_forms(L::AbstractLat, forms::AbstractVector;
                       ambient::Bool = false) -> LatticeWithForms

Equip `L` with an ordered list of additional forms. By default, their matrices
are expressed in `basis_matrix_of_rational_span(L)`, which is the lattice basis
for an integer lattice and the basis vectors of the pseudo-basis otherwise.
With `ambient = true`, the matrices are expressed in the ambient space and are
restricted to the rational span of `L`.

The forms are bilinear for quadratic lattices and sesquilinear with respect to
the involution of `L` for hermitian lattices, linear in the first argument.
"""
function lattice_with_forms(L::AbstractLat, forms::AbstractVector;
                            ambient::Bool = false)
  B = basis_matrix_of_rational_span(L)
  n = ambient ? ncols(B) : nrows(B)
  @req(all(f -> f isa MatElem && size(f) == (n, n), forms),
       "The forms must be square matrices in the specified basis")
  F = typeof(B)[deepcopy(change_base_ring(base_field(L), f)) for f in forms]
  if ambient
    Bstar = _map(transpose(B), involution(ambient_space(L)))
    F = typeof(B)[B * f * Bstar for f in F]
  end
  return LatticeWithForms(L, F)
end

@doc raw"""
    lattice(L::LatticeWithForms) -> AbstractLat

Return the underlying lattice of `L`.
"""
lattice(L::LatticeWithForms) = L.lattice

function Base.show(io::IO, L::LatticeWithForms)
  print(io, "Lattice with ", length(L.forms), " additional forms")
end

@doc raw"""
    automorphism_group_generators(L::LatticeWithForms;
                                  ambient_representation::Bool = true,
                                  depth::Int = -1, bacher_depth::Int = 0, kwargs...)

Return generators for the automorphisms of `lattice(L)` preserving every
additional form of `L`. With `ambient_representation = false`, the generators
are expressed in the (pseudo-)basis used by [`lattice_with_forms`](@ref).

By default, the generators act on the ambient space, extending the action by
the identity on the orthogonal complement for the original lattice form.
Preservation of additional forms is required on the rational span of the
lattice, including when their input matrices were given on the ambient space.

The `algorithm`, `depth` and `bacher_depth` keywords are as for
[`automorphism_group_order(::AbstractLat)`](@ref).
"""
function automorphism_group_generators(L::LatticeWithForms;
                                       ambient_representation::Bool = true,
                                       depth::Int = -1, bacher_depth::Int = 0,
                                       kwargs...)
  if isempty(L.forms)
    return automorphism_group_generators(L.lattice; ambient_representation,
                                         depth, bacher_depth, kwargs...)
  end
  gens, _ = _automorphisms_of_lattice_with_forms(L; depth, bacher_depth, kwargs...)
  if ambient_representation
    return _automorphisms_in_ambient_space(L.lattice, gens)
  end
  return gens
end

@doc raw"""
    automorphism_group_order(L::LatticeWithForms;
                             depth::Int = -1, bacher_depth::Int = 0, kwargs...)
                                                              -> ZZRingElem

Return the order of the automorphism group of `lattice(L)` fixing every
additional form of `L`. See
[`automorphism_group_generators(::LatticeWithForms)`](@ref).
"""
function automorphism_group_order(L::LatticeWithForms;
                                  depth::Int = -1, bacher_depth::Int = 0,
                                  kwargs...)
  if isempty(L.forms)
    return automorphism_group_order(L.lattice; depth, bacher_depth, kwargs...)
  end
  return _automorphisms_of_lattice_with_forms(L; depth, bacher_depth, kwargs...)[2]
end

function _automorphisms_of_lattice_with_forms(
  L::LatticeWithForms{<:AbstractLat{<:NumField}};
  depth::Int = -1, bacher_depth::Int = 0,
  algorithm::Symbol = :plesken_souvignier,
)
  @req algorithm in (:partition_backtrack, :plesken_souvignier) "Unknown algorithm"
  @req rank(L.lattice) == 0 || is_definite(L.lattice) "The lattice must be definite"
  return _automorphisms_of_trace_forms(L.lattice, L.forms;
                                       depth, bacher_depth, algorithm)
end

# C expresses the absolute basis in the pseudo-basis where F is given.
function _Zforms_of_forms(F::Vector, C::MatElem, inv)
  Cstar = _map(transpose(C), inv)
  return QQMatrix[map_entries(absolute_tr, C * f * Cstar) for f in F]
end

@doc raw"""
    is_isometric_with_isometry(L::LatticeWithForms, M::LatticeWithForms;
                               depth::Int = -1, bacher_depth::Int = 0, kwargs...)
                                                           -> Bool, MatElem

Return whether there is an isometry from `lattice(L)` to `lattice(M)` carrying
each additional form of `M` to the form at the same index in `L`, together
with such an isometry when one exists. The lists must have the same length.

The returned matrix `T` is expressed in the two (pseudo-)bases. It satisfies
$T G_M T^* = G_L$ for the original Gram matrices and $T H_k T^* = F_k$ for
every pair of additional forms. Here $^*$ denotes transpose followed by the
involution, which is trivial for quadratic lattices. On failure the second
result is a zero-by-zero matrix.

The `algorithm`, `depth` and `bacher_depth` keywords are as for
[`is_isometric_with_isometry(::AbstractLat, ::AbstractLat)`](@ref).
"""
function is_isometric_with_isometry(L::LatticeWithForms, M::LatticeWithForms;
                                    depth::Int = -1, bacher_depth::Int = 0,
                                    kwargs...)
  @req(length(L.forms) == length(M.forms),
       "The lists of forms must have the same length")
  @req(base_field(L.lattice) === base_field(M.lattice) &&
       base_ring(L.lattice) == base_ring(M.lattice),
       "The lattices must have the same base field and base ring")
  @req(involution(ambient_space(L.lattice)) ==
       involution(ambient_space(M.lattice)),
       "The lattices must have the same involution")
  if rank(L.lattice) != rank(M.lattice)
    return false, zero_matrix(base_field(L.lattice), 0, 0)
  end
  if isempty(L.forms)
    return is_isometric_with_isometry(L.lattice, M.lattice;
                                      depth, bacher_depth, kwargs...)
  end
  return _isometry_of_lattices_with_forms(L, M; depth, bacher_depth, kwargs...)
end

function _isometry_of_lattices_with_forms(
  L::LatticeWithForms{<:AbstractLat{<:NumField}},
  M::LatticeWithForms{<:AbstractLat{<:NumField}};
  depth::Int = -1, bacher_depth::Int = 0,
  algorithm::Symbol = :plesken_souvignier,
)
  return _isometry_of_trace_forms(L.lattice, L.forms, M.lattice, M.forms;
                                  depth, bacher_depth, algorithm)
end

@doc raw"""
    is_isometric(L::LatticeWithForms, M::LatticeWithForms;
                 depth::Int = -1, bacher_depth::Int = 0, kwargs...) -> Bool

Return whether there is an isometry preserving the ordered additional forms.
See [`is_isometric_with_isometry(::LatticeWithForms, ::LatticeWithForms)`](@ref).
"""
function is_isometric(L::LatticeWithForms, M::LatticeWithForms;
                      depth::Int = -1, bacher_depth::Int = 0, kwargs...)
  if isempty(L.forms) && isempty(M.forms)
    return is_isometric(L.lattice, M.lattice; depth, bacher_depth, kwargs...)
  end
  return is_isometric_with_isometry(L, M; depth, bacher_depth, kwargs...)[1]
end

################################################################################
#
#  Maximal sublattices
#
################################################################################

function maximal_sublattices(L::AbstractLat, p; use_auto::Bool = false,
                                           callback = false, max = inf)
  @req base_ring(L) == order(p) "Incompatible arguments: p must be an ideal in the base ring of L"

  B = local_basis_matrix(L, p; type = :submodule)
  full_rank = rank(matrix(L.pmat)) == Hecke.max(nrows(L.pmat), ncols(L.pmat))
  n = nrows(B)
  R = base_ring(L)
  K = nf(R)
  k, h = residue_field(R, p)
  hext = extend(h, K)
  use_auto = (is_definite(L) && full_rank) ? use_auto : false

  if use_auto
    G = automorphism_group_generators(L)
    Binv = inv(B)
    adjust_gens = [transpose(B*g*Binv) for g in G]
    adjust_gens_mod_p = [map_entries(hext, g) for g in adjust_gens]
    adjust_gens_mod_p = [g for g in adjust_gens_mod_p if !is_diagonal(g)]
    use_auto = length(adjust_gens_mod_p) >= 1
  end

  if use_auto
    Ls = line_orbits(adjust_gens_mod_p)
  else
    Ls = maximal_subspaces(k, n)
  end

  pML = p * pseudo_matrix(L)
  result = typeof(L)[]
  keep = true
  cont = true
  E = Int[]
  for i in 1:length(Ls)
    if use_auto
      m = map_entries(y -> hext\y, (kernel(matrix(Ls[i][1]); side = :left)))
    else
      m = map_entries(y -> hext\y, Ls[i])
    end
    LL = lattice(ambient_space(L), _sum_modules(L, pseudo_matrix(m * B), pML))
    if !(callback isa Bool)
      keep, cont = callback(result, LL)::Tuple{Bool, Bool}
    end
    if keep
      push!(result, LL)
      push!(E, use_auto ? Ls[i][2] : 1)
    end
    if !cont
      break
    end
    if length(result) >= max
      break
    end
  end
  return result, E
end

################################################################################
#
#  Minimal superlattices
#
################################################################################

function minimal_superlattices(L::AbstractLat, p; use_auto::Bool = false,
                                             callback = false, max = inf)
  @req base_ring(L) == order(p) "Incompatible arguments: p must be an ideal in the base ring of L"

  B = local_basis_matrix(L, p; type = :submodule)
  full_rank = rank(matrix(L.pmat)) == Hecke.max(nrows(L.pmat), ncols(L.pmat))
  n = nrows(B)
  R = base_ring(L)
  K = nf(R)
  k, h = residue_field(R, p)
  hext = extend(h, K)
  use_auto = (is_definite(L) && full_rank) ? use_auto : false

  if use_auto
    G = automorphism_group_generators(L)
    Binv = inv(B)
    adjust_gens = [B*g*Binv for g in G]
    adjust_gens_mod_p = [map_entries(hext, g) for g in adjust_gens]
    adjust_gens_mod_p = [g for g in adjust_gens_mod_p if !is_diagonal(g)]
    use_auto = length(adjust_gens_mod_p) >= 1
  end

  if use_auto
    Ls = line_orbits(adjust_gens_mod_p)
  else
    Ls = enumerate_lines(k, n)
  end

  pinv = inv(p)
  ML = pseudo_matrix(L)
  result = typeof(L)[]
  keep = true
  cont = true
  E = Int[]
  for v in Ls
    l = use_auto ? transpose(matrix(v[1])) : transpose(matrix(v))
    m = map_entries(y -> hext\y, l)
    ppm = pseudo_matrix(m*B, [pinv])
    LL = lattice(ambient_space(L), _sum_modules(L, ML, ppm))
    if !(callback isa Bool)
      keep, cont = callback(result, LL)
    end
    if keep
      push!(result, LL)
      push!(E, use_auto ? v[2] : 1)
    end
    if !cont
      break
    end
    if length(result) >= max
      break
    end
  end
  return result, E
end

################################################################################
#
#  Direct sums/direct products/biproducts
#
################################################################################

@doc raw"""
    direct_sum(x::T, y::T...) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}
    direct_sum(x::Vector{T}) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}

Given a collection of quadratic or hermitian lattices $L_1, \ldots, L_n$,
return their direct sum $L := L_1 \oplus \ldots \oplus L_n$ as modules, together
with the injections $L_i \to L$ (seen as maps between the corresponding
ambient spaces).

For modules, finite direct sums and finite direct products agree and they are
therefore called biproducts.
If one wants to obtain `L` as a direct product with the projections $L \to L_i$,
one should call `direct_product(x)`.
If one wants to obtain `L` as a biproduct with the injections $L_i \to L$ and the
projections $L \to L_i$, one should call `biproduct(x)`.

!!! warning
    The projections $L\to L_i$ are morphisms of modules but not of lattices,
    since the associated quadratic/hermitian forms are not preserved.
"""
function direct_sum(x::Vector{T};cached::Bool=true) where T <: AbstractLat
  W, inj = direct_sum(ambient_space.(x); cached)
  H = _biproduct(x)
  return lattice(W, H), inj
end

direct_sum(x::AbstractLat, y::AbstractLat...; cached::Bool=true) = direct_sum(collect((x, y...)); cached)

@doc raw"""
    direct_product(x::T, y::T...) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}
    direct_product(x::Vector{T}) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}

Given a collection of quadratic or hermitian lattices $L_1, \ldots, L_n$,
return their direct product $L := L_1 \times \ldots \times L_n$ as modules, together
with the projections $L \to L_i$ (seen as maps between the corresponding
ambient spaces).

For modules, finite direct sums and finite direct products agree and they are
therefore called biproducts.
If one wants to obtain `L` as a direct sum with the injections $L_i \to L$,
one should call `direct_sum(x)`.
If one wants to obtain `L` as a biproduct with the injections $L_i \to L$ and the
projections $L \to L_i$, one should call `biproduct(x)`.

!!! warning
    The projections $L\to L_i$ are morphisms of modules but not of lattices,
    since the associated quadratic/hermitian forms are not preserved.
"""
function direct_product(x::Vector{T};cached::Bool=true) where T <: AbstractLat
  W, proj = direct_product(ambient_space.(x); cached)
  H = _biproduct(x)
  return lattice(W, H), proj
end

direct_product(x::AbstractLat, y::AbstractLat...) = direct_product(collect((x, y...)))

@doc raw"""
    biproduct(x::T, y::T...) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}, Vector{AbstractSpaceMor}
    biproduct(x::Vector{T}) where T <: AbstractLat -> T, Vector{AbstractSpaceMor}, Vector{AbstractSpaceMor}

Given a collection of quadratic or hermitian lattices $L_1, \ldots, L_n$,
return their biproduct $L := L_1 \oplus \ldots \oplus L_n$ as modules, together
with the injections $L_i \to L$ and the projections $L \to L_i$ (seen as maps
between the corresponding ambient spaces).

For modules, finite direct sums and finite direct products agree and they are
therefore called biproducts.
If one wants to obtain `L` as a direct sum with the injections $L_i \to L$,
one should call `direct_sum(x)`.
If one wants to obtain `L` as a direct product with the projections $L \to L_i$,
one should call `direct_product(x)`.

!!! warning
    The projections $L\to L_i$ are morphisms of modules but not of lattices,
    since the associated quadratic/hermitian forms are not preserved.
"""
function biproduct(x::Vector{T}; cached::Bool=true) where T <: AbstractLat
  W, inj, proj = biproduct(ambient_space.(x); cached)
  H = _biproduct(x)
  return lattice(W, H), inj, proj
end

biproduct(x::AbstractLat, y::AbstractLat...; cached::Bool=true) = biproduct(collect((x, y...)); cached)

function _biproduct(x::Vector{T}) where T <: AbstractLat
  px = pseudo_matrix.(x)
  Mpx = matrix.(px)
  H = pseudo_matrix(diagonal_matrix(Mpx),
                    reduce(vcat, coefficient_ideals.(px)))
  return H
end

################################################################################
#
#  Orthogonal complement
#
################################################################################

@doc raw"""
    orthogonal_submodule(L::AbstractLat, M::AbstractLat) -> AbstractLat

Return the largest submodule of `L` orthogonal to `M`.
"""
function orthogonal_submodule(L::AbstractLat, M::AbstractLat)
  @req ambient_space(M) == ambient_space(L) "Lattices must be in the same ambient space"
  V = ambient_space(L)
  EM = basis_matrix_of_rational_span(M)
  Morth = orthogonal_complement(V, EM)
  N = lattice(V, Morth)
  N = intersect(L, N)
  return primitive_closure(L, N)
end

# does not seem to work either
function _orthogonal_complement(v::Vector, L::AbstractLat)
  V = ambient_space(L)
  M = matrix(base_ring(V), 1, length(v), v)
  ge = gens(L)
  ge_or = copy(ge)
    for i in 1:length(ge)
    # <v, v> = 1
    ge_or[i] = ge[i] - inner_product(V, ge[i], v) .* v
    @assert inner_product(V, ge_or[i], v) == 0
  end
  pm = pseudo_hnf_kb(pseudo_matrix(transpose(matrix(ge_or))), :lowerleft)
  i = 1
  while is_zero_row(pm.matrix, i)
    i += 1
  end

  pm = sub(pm, i:nrows(pm), 1:ncols(pm))

  return lattice(V, pm)
end

################################################################################
#
#  Maximal integral lattices
#
################################################################################

@doc raw"""
    is_maximal_integral(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}) -> Bool, AbstractLat

Given a lattice `L` and a prime ideal `p` of the fixed ring $\mathcal O_K$ of
`L`, return whether the completion of `L` at `p` has integral norm and that `L` has no
proper overlattice satisfying this property.

If the norm of `L` is not integral at `p`, the second output is `L` by default.
Otherwise, either `L` is maximal at `p` and the second output is `L`, or the
second output is a lattice `M` in the ambient space of `L` whose completion
at `p` is a minimal overlattice of $L_p$ with integral norm.
"""
is_maximal_integral(::AbstractLat, p)

@doc raw"""
    is_maximal_integral(L::AbstractLat) -> Bool, AbstractLat

Given a lattice `L`, return whether `L` has integral norm and has no proper
overlattice satisfying this property.

If the norm of `L` is not integral, the second output is `L` by default.
Otherwise, either `L` is maximal and the second output is `L`, or the second
output is a minimal overlattice `M` of `L` with integral norm.
"""
is_maximal_integral(::AbstractLat)

@doc raw"""
    is_maximal(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}) -> Bool, AbstractLat

Given a lattice `L` and a prime ideal `p` in the fixed ring $\mathcal O_K$ of
`L` such that the norm of $L_p$ is integral, return whether `L` is maximal
integral at `p`.

If `L` is locally maximal at `p`, the second output is `L`, otherwise it is
a lattice `M` in the same ambient space of `L` whose completion at `p` has
integral norm and is a proper overlattice of $L_p$.
"""
is_maximal(::AbstractLat, p)

@doc raw"""
    maximal_integral_lattice(L::AbstractLat, p::AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}) -> AbstractLat

Given a lattice `L` and a prime ideal `p` of the fixed ring $\mathcal O_K$ of
`L` such that the norm of $L_p$ is integral, return a lattice `M` in the
ambient space of `L` which is maximal integral at `p` and which agrees
with `L` locally at all the places different from `p`.
"""
maximal_integral_lattice(::AbstractLat, p)

@doc raw"""
    maximal_integral_lattice(L::AbstractLat) -> AbstractLat

Given a lattice `L` with integral norm, return a maximal integral overlattice
`M` of `L`.
"""
maximal_integral_lattice(::AbstractLat)

@doc raw"""
    maximal_integral_lattice(V::AbstractSpace) -> AbstractLat

Given a space `V`, return a lattice in `V` with integral norm
and which is maximal in `V` satisfying this property.
"""
maximal_integral_lattice(::AbstractSpace)

################################################################################
#
#  Primitive closure
#
################################################################################

@doc raw"""
    primitive_closure(M::AbstractLat, N::AbstractLat) -> AbstractLat

Given two lattices `M` and `N` defined over a number field `E`, with
$N \subseteq E\otimes M$, return the primitive closure $M \cap E\otimes N$
of `N` in `M`.

One can also use the alias `saturate(L, M)`.
"""
function primitive_closure(M::AbstractLat, N::AbstractLat)
  @assert has_ambient_space(N) && has_ambient_space(M)
  @req ambient_space(N) === ambient_space(M) "Lattices must be in the same ambient space"
  Mres, f = restrict_scalars_with_map(M, QQ)
  Nres = restrict_scalars(N, f)
  Lres = primitive_closure(Mres, Nres)
  B = basis_matrix(Lres)
  B2 = [f(B[i,:]) for i in 1:nrows(B)]
  return lattice(ambient_space(M), B2)
end

@doc raw"""
    saturate(L::AbstractLat, M::AbstractLat) -> AbstractLat

Alias for `primitive_closure`.
"""
saturate(L::AbstractLat, M::AbstractLat) = primitive_closure(L::AbstractLat, M::AbstractLat)
