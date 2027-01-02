@doc raw"""
    close_vectors(L:ZZLat, v:Vector, [lb,], ub;
                  check::Bool = false, algorithm::Symbol = :default)
                                            -> Vector{Tuple{Vector{Int}}, QQFieldElem}

Return all tuples `(x, d)` where `x` is an element of `L` such that `d = b(v -
x, v - x) <= ub`. If `lb` is provided, then also `lb <= d`.

If `filter` is not `nothing`, then only those `x` with `filter(x)` evaluating
to `true` are returned.

By default, it will be checked whether `L` is positive definite. This can be
disabled setting `check = false`.

Both input and output are with respect to the basis matrix of `L`.

The supported algorithms are `:embedding`, which reduces the problem to short
vector enumeration in one additional dimension, and `:fincke_pohst`, which
enumerates the target-shifted ellipsoid directly. The value `:default`
currently selects `:fincke_pohst`.

# Examples

```jldoctest
julia> L = integer_lattice(matrix(QQ, 2, 2, [1, 0, 0, 2]));

julia> close_vectors(L, [1, 1], 1)
3-element Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}:
 ([2, 1], 1)
 ([0, 1], 1)
 ([1, 1], 0)

julia> close_vectors(L, [1, 1], 1, 1)
2-element Vector{Tuple{Vector{ZZRingElem}, QQFieldElem}}:
 ([2, 1], 1)
 ([0, 1], 1)
```
"""
close_vectors(L::ZZLat, v::Vector, arg...; kw...)

function _close_vector_and_assemble(v::V, transform::U, dotransform::Bool,
                                    tmp::Vector{ZZRingElem}, buffers,
                                    elem_type::Type{S}) where {V, U, S}
  if dotransform
    return S.(_transform(v, transform, tmp))
  else
    return S.(v)
  end
end

# With machine integers `v*transform` is computed in the two buffers, so that
# only the result is allocated.
function _close_vector_and_assemble(v::Vector{Int}, transform::ZZMatrix,
                                    dotransform::Bool, tmp::Vector{ZZRingElem},
                                    (a, b)::NTuple{2, ZZMatrix}, ::Type{Int})
  for i in 1:length(v)
    a[1, i] = v[i]
  end
  mul!(b, a, transform)
  return Int[Int(getindex!(tmp[1], b, 1, i)) for i in 1:length(v)]
end

# a row is a new matrix, so it is transformed in place
function _close_vector_and_assemble(v::ZZMatrix, transform, dotransform::Bool,
                                    tmp::Vector{ZZRingElem}, buffers,
                                    ::Type{ZZMatrix})
  return dotransform ? mul!(v, transform) : v
end

function _close_vectors_gram(::Type{T}, _G, target::Vector{QQFieldElem},
                             lowerbound, upperbound::QQFieldElem,
                             elem_type::Type{S}; hard::Bool = false) where {T, S}
  if nrows(_G) == 0
    # the only vector of the zero lattice is at distance 0 from the target
    cv = Tuple{_fp_vector_type(S), QQFieldElem}[]
    if lowerbound === nothing || lowerbound <= 0
      push!(cv, (_fp_vector(S, 0), zero(QQ)))
    end
    return cv
  end
  d = denominator(_G)
  G = change_base_ring(ZZ, d * _G)
  if hard
    Glll, transform = lll_gram_with_transform(
      G, LLLContext(0.99999999999999, 0.500000000001, :gram))
  else
    Glll, transform = lll_gram_with_transform(
      G, LLLContext(0.9999, 0.5001, :gram))
  end

  if isone(transform)
    target_lll = copy(target)
    output_transform = nothing
  else
    # Glll = transform * G * transform^t and enumerated row vectors are
    # mapped back by x * transform, hence target_lll * transform = target.
    target_lll = Vector{QQFieldElem}(target * inv(transform))
    output_transform = transform
  end

  D = _finckepohst_target_denominator(target_lll)
  scale = d * D^2
  ub = floor(ZZRingElem, scale * upperbound)
  lb = lowerbound === nothing ? nothing : ceil(ZZRingElem, scale * lowerbound)

  n = nrows(G)
  tmp = zeros_array(ZZ, n)
  dotransform = output_transform !== nothing
  buffers = (zero_matrix(ZZ, 1, n), zero_matrix(ZZ, 1, n))
  cleanvec = v -> _close_vector_and_assemble(v, output_transform, dotransform,
                                             tmp, buffers, elem_type)
  cleanscalar = l -> l//scale

  return __enumerate_gram(T, Glll, lb, ub, QQFieldElem, cleanvec,
                          cleanscalar, elem_type; target = target_lll)
end

function _close_vectors(L::ZZLat, v::Vector{QQFieldElem}, lowerbound,
                        upperbound::QQFieldElem,
                        elem_type::Type{S} = ZZRingElem;
                        algorithm = Val(:embedding), kw...) where {S}
  mode = algorithm isa Symbol ? Val(algorithm) : algorithm
  return _close_vectors(mode, L, v, lowerbound, upperbound,
                        elem_type; kw...)
end

function _close_vectors(::Val{:default}, L::ZZLat, v::Vector{QQFieldElem},
                        lowerbound, upperbound::QQFieldElem,
                        elem_type::Type{S} = ZZRingElem; kw...) where {S}
  return _close_vectors(Val(:fincke_pohst), L, v, lowerbound, upperbound,
                        elem_type; kw...)
end

function _close_vectors(::Val{:fincke_pohst}, L::ZZLat,
                        v::Vector{QQFieldElem}, lowerbound,
                        upperbound::QQFieldElem,
                        elem_type::Type{S} = ZZRingElem;
                        sorting::Bool = false, check=true) where {S}
  V = rational_span(L)
  G1 = gram_matrix(V)
  if check
    @req is_definite(L) == true && (rank(L) == 0 || G1[1, 1] > 0) "lattice must be positive definite"
    @req rank(L) == length(v) "lattice must have the same rank as the length of the vector in the second argument"
  end
  cv = _close_vectors_gram(FinckePohstInt, G1, v, lowerbound, upperbound,
                           elem_type)
  if sorting
    sort!(cv, by = x -> x[1])
  end
  return cv
end

function _close_vectors(::Val{A}, L::ZZLat, v::Vector{QQFieldElem},
                        lowerbound, upperbound::QQFieldElem,
                        elem_type::Type{S} = ZZRingElem; kw...) where {A, S}
  throw(ArgumentError("Unsupported close vector algorithm: :$(A)"))
end

function close_vectors(L::ZZLat, v::Vector, upperbound, elem_type::Type{S} = ZZRingElem; kw...) where {S}
  @req upperbound >= 0 "The upper bound must be non-negative"
  return _close_vectors(L, QQ.(v), nothing, QQ(upperbound), elem_type; kw...)
end

function close_vectors_iterator(L::ZZLat, v::Vector, upperbound, elem_type::Type{S} = ZZRingElem; kw...) where {S}
  @req upperbound >= 0 "The upper bound must be non-negative"
  return _close_vectors_iterator(L, QQ.(v), nothing, QQ(upperbound), elem_type; kw...)
end

function close_vectors(L::ZZLat, v::Vector, lowerbound, upperbound, elem_type::Type{S} = ZZRingElem; kw...) where {S}
  @req upperbound >= 0 "The upper bound must be non-negative"
  @req lowerbound >= 0 "The lower bound must be non-negative"
  return _close_vectors(L, QQ.(v), QQ(lowerbound), QQ(upperbound), elem_type; kw...)
end

function close_vectors_iterator(L::ZZLat, v::Vector, lowerbound, upperbound, elem_type::Type{S} = ZZRingElem; kw...) where {S}
  @req upperbound >= 0 "The upper bound must be non-negative"
  @req lowerbound >= 0 "The lower bound must be non-negative"
  return _close_vectors_iterator(L, QQ.(v), QQ(lowerbound), QQ(upperbound), elem_type; kw...)
end

function _close_vectors(::Val{:embedding}, L::ZZLat,
                        v::Vector{QQFieldElem}, lowerbound,
                        upperbound::QQFieldElem,
                        elem_type::Type{S} = ZZRingElem;
                        sorting::Bool = false, check=true) where {S}
  epsilon = QQ(1//10)   # some number > 0, not sure how it influences performance
  d = length(v)
  V = rational_span(L)
  G1 = gram_matrix(V)
  if check
    @req is_definite(L) == true && (rank(L) == 0 || G1[1, 1] > 0) "lattice must be positive definite"
    @req rank(L) == d "lattice must have the same rank as the length of the vector in the second argument"
  end

  epsilon = QQ(1//10)   # some number > 0, not sure how it influences performance

  # Define
  # G = [ G1 | 0 ]
  #     [  0 | e ]
  # where e = upperbound//3 + epsilon
  # Define
  # B = [ 1  | 0 ]
  #     [ -v | 1 ]
  # Since we will be working in the rational_span(L) + Qw with w^2 = e.
  # Construct new gram matrix with respect to B:
  # [ G1   | (-v*G1)'    ]
  # [-v*G1 |  v*G1*v'+ e ]

  e = upperbound//3 + epsilon
  gram = zero_matrix(QQ, d + 1, d + 1)
  _copy_matrix_into_matrix(gram, 1, 1, G1)
  gram[d+1, d+1] = e + inner_product(V,v,v)
  vv = -v*G1
  for i in 1:d
    gram[d+1,i] = vv[i]
    gram[i,d+1] = vv[i]
  end

  delta = QQ(4//3)*upperbound + epsilon # this is upperbound + e
  if lowerbound === nothing
    sv = _short_vectors_gram(Vector, gram, delta, elem_type)
  else
    sv = _short_vectors_gram(Vector, gram, (lowerbound + e), delta, elem_type)
  end
  cv = Vector{Tuple{Vector{elem_type}, QQFieldElem}}()
  for a in sv
    _a, _l = a
    al = _a[end]
    if iszero(al)
      continue
    end
    @assert al == 1 || al == -1

    if al == -1
      x = elem_type[-_a[i] for i in 1:d]
    else
      x = elem_type[_a[i] for i in 1:d]
    end

    dist = _l - e

    @hassert :Lattice 3 inner_product(V, QQFieldElem.(x) - v, QQFieldElem.(x) - v) == dist

    push!(cv, (x, dist))
  end

  if sorting
    sort!(cv, by = x -> x[1])
  end
  return cv
end

function _close_vectors_iterator(L::ZZLat, v::Vector{QQFieldElem}, lowerbound,
                                 upperbound::QQFieldElem,
                                 elem_type::Type{S} = ZZRingElem;
                                 algorithm = Val(:fincke_pohst), kw...) where {S}
  mode = algorithm isa Symbol ? Val(algorithm) : algorithm
  return _close_vectors_iterator(mode, L, v, lowerbound, upperbound,
                                 elem_type; kw...)
end

function _close_vectors_iterator(::Val{:default}, L::ZZLat,
                                 v::Vector{QQFieldElem}, lowerbound,
                                 upperbound::QQFieldElem,
                                 elem_type::Type{S} = ZZRingElem; kw...) where {S}
  return _close_vectors_iterator(Val(:fincke_pohst), L, v, lowerbound,
                                 upperbound, elem_type; kw...)
end

function _close_vectors_iterator(::Val{:fincke_pohst}, L::ZZLat,
                                 v::Vector{QQFieldElem}, lowerbound,
                                 upperbound::QQFieldElem,
                                 elem_type::Type{S} = ZZRingElem;
                                 sorting::Bool = false, check=true,
                                 filter=nothing) where {S}
  V = rational_span(L)
  G1 = gram_matrix(V)
  if check
    @req is_definite(L) == true && (rank(L) == 0 || G1[1, 1] > 0) "lattice must be positive definite"
    @req rank(L) == length(v) "lattice must have the same rank as the length of the vector in the second argument"
  end
  return _close_vectors_gram(FinckePohstIntIterCtx, G1, v, lowerbound,
                             upperbound, elem_type)
end

function _close_vectors_iterator(::Val{A}, L::ZZLat,
                                 v::Vector{QQFieldElem}, lowerbound,
                                 upperbound::QQFieldElem,
                                 elem_type::Type{S} = ZZRingElem; kw...) where {A, S}
  throw(ArgumentError("Unsupported close vector algorithm: $(A)"))
end

function _close_vectors_iterator(::Val{:embedding}, L::ZZLat,
                                 v::Vector{QQFieldElem}, lowerbound,
                                 upperbound::QQFieldElem,
                                 elem_type::Type{S} = ZZRingElem;
                                 sorting::Bool = false, check=true,
                                 filter=nothing) where {S}
  d = length(v)
  V = rational_span(L)
  G1 = gram_matrix(V)
  if check
    @req is_definite(L) == true && (rank(L) == 0 || G1[1, 1] > 0) "lattice must be positive definite"
    @req rank(L) == d "lattice must have the same rank as the length of the vector in the second argument"
  end

  epsilon = QQ(1//10)   # some number > 0, not sure how it influences performance

  # Define
  # G = [ G1 | 0 ]
  #     [  0 | e ]
  # where e = upperbound//3 + epsilon
  # Define
  # B = [ 1  | 0 ]
  #     [ -v | 1 ]
  # Since we will be working in the rational_span(L) + Qw with w^2 = e.
  # Construct new gram matrix with respect to B:
  # [ G1   | (-v*G1)'    ]
  # [-v*G1 |  v*G1*v'+ e ]

  e = upperbound//3 + epsilon
  gram = zero_matrix(QQ, d + 1, d + 1)
  _copy_matrix_into_matrix(gram, 1, 1, G1)
  gram[d+1, d+1] = e + inner_product(V,v,v)
  vv = -v*G1
  for i in 1:d
    gram[d+1,i] = vv[i]
    gram[i,d+1] = vv[i]
  end

  delta = QQ(4//3)*upperbound + epsilon # this is upperbound + e

  # Only LatEnumCtx has the right traversal order for this to be efficient
  sv = _short_vectors_gram(LatEnumCtx, gram, lowerbound === nothing ? 0 : (lowerbound + e), delta, elem_type)

  C = LatCloseEnumCtx{typeof(sv), elem_type}(sv, e, d)

  return C
end

Base.IteratorSize(::Type{<:LatCloseEnumCtx}) = Base.SizeUnknown()

Base.eltype(::Type{LatCloseEnumCtx{X, elem_type}}) where {X, elem_type} = Tuple{Vector{elem_type}, QQFieldElem}

function Base.iterate(C::LatCloseEnumCtx{X, elem_type}, start = nothing) where {X, elem_type}
  e = C.e
  d = C.d

  if start === nothing
    it = iterate(C.short_vector_iterator)
  else
    it = iterate(C.short_vector_iterator, start)
  end

  @label main

  if it === nothing
    return nothing
  end

  st = it[2]::Int
  _a, _l = it[1]::Tuple{Vector{elem_type}, QQFieldElem}
  al = _a[end]
  if iszero(al)
    it = iterate(C.short_vector_iterator, st)
    @goto main
  end

  @assert al == 1 || al == -1

  if al == -1
    x = elem_type[-_a[i] for i in 1:d]
  else
    x = elem_type[_a[i] for i in 1:d]
  end
  dist = _l - e

  return (x, dist), st
end


# If there are more than `limit` closest vectors, only `limit + 1` of them
# are returned.
function _closest_vectors(L::ZZLat, v::Vector, elem_type::Type{S} = ZZRingElem;
                          limit::Int = typemax(Int), kw...) where S
  lowerbound = 0
  if gram_matrix(L)[1,1]<0
    L = rescale(L,-1)
  end
  # Two upper bounds for the distance of `v` to the lattice: its distance to
  # the lattice vector with the rounded coordinates and the trace of the Gram
  # matrix. Neither is always the smaller one.
  G = gram_matrix(L)
  vQ = QQFieldElem[QQ(x) for x in v]
  w = matrix(QQ, 1, length(v), [x - round(ZZRingElem, x) for x in vQ])
  cur_min = min((w*G*transpose(w))[1, 1], sum(diagonal(G)))
  cur_vec = _fp_vector_type(S)[]

  done = false
  while !done
    done = true
    for (x, l) in close_vectors_iterator(L, v, lowerbound, cur_min, elem_type; kw...)
      if l == cur_min
        push!(cur_vec, x)
        length(cur_vec) > limit || continue
        iszero(cur_min) && return cur_min, cur_vec
        # Too many, unless there is a closer vector. The distances are
        # multiples of `step`, so a closer one is closer by at least `step`.
        step = QQ(1, denominator(gram_matrix(L))*lcm(denominator.(vQ))^2)
        closer = iterate(close_vectors_iterator(L, v, lowerbound, cur_min - step,
                                                elem_type; kw...))
        closer === nothing && return cur_min, cur_vec
        l = closer[1][2]
      end
      if l < cur_min
        empty!(cur_vec)
        cur_min = l
        done = false
        break
      end
    end
  end

  return cur_min, cur_vec
end

################################################################################
#
#  Legacy interface
#
################################################################################

function closest_vectors(L::ZZLat, v::MatrixElem{T} , upperbound::T; kw...) where T <: RingElem
  _v = T[v[i] for i in 1:nrows(v)]
  return first.(close_vectors(L, _v, upperbound; kw...))
end
@doc raw"""
    _convert_type(G::MatrixElem{T}, K::MatrixElem{T}, d::T) -> Tuple{ZZLat, MatrixElem{T}, T}
Where T is a concrete type, e.g. ZZRingElem, QQFieldElem, etc.
Converts a quadratic triple QT = [Q, K, d] to the input values required for closest vector problem (CVP).
"""
function _convert_type(G::MatrixElem{T}, K::MatrixElem{T}, d::T) where T <: RingElem
  @req all(G[i,i]>0 for i in 1:nrows(G)) "G must be positive definite"  #cheap sanity check
  Q = G
  vector = -solve(Q, K; side = :right) #-inv(Q) * K
  upperbound = (transpose(vector) * Q * vector)[1,1] - d
  Lattice = integer_lattice(gram = Q, check = false)
  return Lattice, vector, upperbound
end

@doc raw"""
    _convert_type(L::ZZLat, v::MatrixElem{T}, c::T) -> Tuple{QQMatrix, QQMatrix, QQFieldElem}

Where T is a concrete type, e.g. ZZRingElem, QQFieldElem, etc.
Converts the input values from closest vector enumeration (CVE) to the corresponding quadratic triple QT = [Q, K, d].
"""
function _convert_type(L::ZZLat, v::MatrixElem{T}, c::T) where T <: RingElem
  V = ambient_space(L)
  Q = gram_matrix(V)
  @req all(Q[i,i]>0 for i in 1:nrows(Q)) "L must be definite"
  K = -Q*v
  v = vec([i for i in v])
  d = inner_product(V,v,v)-c
  return Q, K, d
end

@doc raw"""
    closest_vectors(Q::MatrixElem{T}, L::MatrixElem{T},
                    c::T; equal::Bool = false, sorting::Bool = false)
                                                    -> Vector{Vector{ZZRingElem}}


Return all the integer vectors `x` of length n such that the inhomogeneous
quadratic function `q_{QT}(x) := xQx + 2xL + c <= 0` corresponding to an n
variabled quadratic triple. If the optional argument ``equal = true``, it
return all vectors `x` such that `q_{QT}(x) = 0`. By default ``equal = false``.
If the argument ``sorting = true``, then we get a a list of sorted vectors.
The Default value for ``sorting`` is set to ``false``.
"""
function closest_vectors(G::MatrixElem{T}, L::MatrixElem{T}, c::T;
                   equal::Bool = false, sorting::Bool = false) where T <: RingElem
  Lattice, vector, upperbound = _convert_type(G, L, c)
  if equal
    cv = _close_vectors(Lattice, QQFieldElem[vector[i, 1] for i in 1:nrows(vector)],
                                     QQ(upperbound),
                                     QQ(upperbound); sorting = sorting)
    return map(x -> ZZRingElem.(x), first.(cv))
  else
    cv = _close_vectors(Lattice, QQFieldElem[vector[i, 1] for i in 1:nrows(vector)],
                                     nothing,
                                     QQ(upperbound); sorting = sorting)
    return map(x -> ZZRingElem.(x), first.(cv))
  end
end
