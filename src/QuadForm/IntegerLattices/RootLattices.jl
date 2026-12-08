################################################################################
#
#  Root lattice constructor
#
################################################################################

@doc raw"""
    root_lattice(R::Symbol, n::Int, s::RationalUnion = 1) -> ZZLat

Return the root lattice ``L`` of type `R` given by `:A`, `:D` or `:E` with
parameter `n`.

The type `:I` with parameter `n = 1` is also allowed and denotes the odd
unimodular lattice of rank 1.

The nonzero rational number `s`, which is ``1`` by default, is a scaling factor: if
`s` is different from ``1``, then return the rescaled lattice ``L(s)``.

# Examples
```jldoctest
julia> root_lattice(:E, 8)
Integer lattice of rank 8 and degree 8
with gram matrix
[ 2   -1    0    0    0    0    0    0]
[-1    2   -1    0    0    0    0    0]
[ 0   -1    2   -1    0    0    0   -1]
[ 0    0   -1    2   -1    0    0    0]
[ 0    0    0   -1    2   -1    0    0]
[ 0    0    0    0   -1    2   -1    0]
[ 0    0    0    0    0   -1    2    0]
[ 0    0   -1    0    0    0    0    2]

julia> root_lattice(:I, 1)
Integer lattice of rank 1 and degree 1
with gram matrix
[1]

julia> root_lattice(:D, 4, -1)
Integer lattice of rank 4 and degree 4
with gram matrix
[-2    0    1    0]
[ 0   -2    1    0]
[ 1    1   -2    1]
[ 0    0    1   -2]
```
"""
function root_lattice(R::Symbol, n::Int, s::RationalUnion = 1)
  @req !iszero(s) "Scaling factor must be nonzero"
  if R === :A
    G = _root_lattice_A(n)
  elseif R === :E
    G = _root_lattice_E(n)
  elseif R === :D
    G = _root_lattice_D(n)
  elseif R === :I
    @req n == 1 "Parameter ($n) for odd root lattice (type $R) must be 1"
    G = QQ[1;]
  else
    error("Type (:$R) must be :A, :D, :E or :I")
  end
  if !isone(s)
    mul!(G, G, s)
  end
  return integer_lattice(; gram=G)
end

@doc raw"""
    root_lattice(R::Vector{Tuple{Symbol,Int}}) -> ZZLat

Return the root lattice of type `R` (see [`root_lattice`](@ref)).

#Example
```jldoctest
julia> root_lattice([(:A,2),(:A,1)])
Integer lattice of rank 3 and degree 3
with gram matrix
[ 2   -1   0]
[-1    2   0]
[ 0    0   2]

```
"""
function root_lattice(R::Vector{Tuple{Symbol,Int}})
  S = QQMatrix[gram_matrix(root_lattice(i[1], i[2])) for i in R]
  return integer_lattice(; gram=block_diagonal_matrix(S))
end

# WARNING: If the ordering of the basis vectors is changed
# several other function need to be changed as well
# A non exhaustive list: _weyl_vector, _highest_root, find_permutaton_and_ADE_type
# _weyl_group, ....
function _root_lattice_A(n::Int)
  @req n > 0 "Parameter ($n) for root lattice of type :A must be positive"
  z = zero_matrix(QQ, n, n)
  for i in 1:n
    z[i, i] = 2
    if i > 1
      z[i, i - 1] = -1
    end
    if i < n
      z[i, i + 1] = -1
    end
  end
  return z
end

# WARNING: If the ordering of the basis vectors is changed
# several other function need to be changed as well
function _root_lattice_D(n::Int)
  @req n >= 2 "Parameter ($n) for root lattices of type :D must be greater or equal to 2"
  if n == 2
    G = matrix(QQ, [2 0 ;0 2])
  elseif n == 3
    return _root_lattice_A(n)
  else
    G = zero_matrix(QQ, n, n)
    G[1,3] = G[3,1] = -1
    for i in 1:n
      G[i,i] = 2
      if 2 <= i <= n-1
        G[i,i+1] = G[i+1,i] = -1
      end
    end
  end
  return G
end

# WARNING: If the ordering of the basis vectors is changed
# several other function need to be changed as well
function _root_lattice_E(n::Int)
  @req n in [6,7,8] "Parameter ($n) for lattice of type :E must be 6, 7 or 8"
  if n == 6
    G = [2 -1 0 0 0 0;
        -1 2 -1 0 0 0;
        0 -1 2 -1 0 -1;
        0 0 -1 2 -1 0;
        0 0 0 -1 2 0;
        0 0 -1 0 0 2]
  elseif n == 7
    G = [2 -1 0 0 0 0 0;
        -1 2 -1 0 0 0 0;
        0 -1 2 -1 0 0 -1;
        0 0 -1 2 -1 0 0;
        0 0 0 -1 2 -1 0;
        0 0 0 0 -1 2 0;
        0 0 -1 0 0 0 2]
  else
    G = [2 -1 0 0 0 0 0 0;
        -1 2 -1 0 0 0 0 0;
        0 -1 2 -1 0 0 0 -1;
        0 0 -1 2 -1 0 0 0;
        0 0 0 -1 2 -1 0 0;
        0 0 0 0 -1 2 -1 0;
        0 0 0 0 0 -1 2 0;
        0 0 -1 0 0 0 0 2]
  end
  return matrix(QQ, G)
end

@doc raw"""
    root_symbols(n::Int) -> Vector{Vector{Tuple{Symbol, Int}}}

Return the list of all ADE root symbols, up to permutation,
whose combined rank is ``n``.

# Examples
```jldoctest
julia> root_symbols(3)
3-element Vector{Vector{Tuple{Symbol, Int64}}}:
 [(:A, 1), (:A, 1), (:A, 1)]
 [(:A, 2), (:A, 1)]
 [(:A, 3)]

```
"""
function root_symbols(n::Int)
  result = Vector{Tuple{Symbol, Int}}[]
  for p in AllParts(n)
    tmp = Vector{Tuple{Symbol, Int}}[]
    for i in p
      symb = Tuple{Symbol, Int}[]
      push!(symb, (:A, i))
      if i >= 4
        push!(symb, (:D, i))
      end
      if i in 6:8
        push!(symb, (:E, i))
      end
      push!(tmp, symb)
    end
    for i in cartesian_product_iterator(tmp; inplace=false)
      push!(result, i)
    end
  end
  return sort!(result)
end

"""
    root_lattices(n::Int) -> Vector{ZZLat}

Return the list of all even root lattices, up to isomorphism, of rank ``n``.

# Examples
```jldoctest
julia> rls = root_lattices(5)
9-element Vector{ZZLat}:
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5
 Integer lattice of rank 5 and degree 5

julia> all(L -> L == root_sublattice(L), rls)
true
```
"""
function root_lattices(n::Int)
  result = ZZLat[]
  for p in AllParts(n)
    tmp = Vector{QQMatrix}[]
    for i in p
      lat = QQMatrix[]
      push!(lat, Hecke._root_lattice_A(i))
      if i >= 4
        push!(lat, Hecke._root_lattice_D(i))
      end
      if i in 6:8
        push!(lat, Hecke._root_lattice_E(i))
      end
      push!(tmp, lat)
    end
    for i in cartesian_product_iterator(tmp; inplace=true)
      g = diagonal_matrix(i)
      push!(result, integer_lattice(; gram=g))
    end
  end
  return result
end

@doc raw"""
    extended_ade(ADE::Symbol, n::Int)

Return the dual intersection matrix of an extended ade Dynkin diagram
as well as the isotropic vector (with positive coefficients in the roots).
"""
function extended_ade(ADE::Symbol, n::Int)
  R = change_base_ring(ZZ,gram_matrix(root_lattice(ADE,n)))
  G = block_diagonal_matrix([ZZ[2;],R])
  if ADE == :E && n == 8
    G[1,n] = -1
    G[n,1] = -1
  end
  if ADE == :E && n == 7
    G[1,2] = -1
    G[2,1] = -1
  end
  if ADE == :E && n == 6
    G[1,n+1] = -1
    G[n+1,1] = -1
  end
  if ADE == :A && n > 1
    G[1,2] = -1
    G[2,1] = -1
    G[1,n+1] = -1
    G[n+1,1] = -1
  end
  if ADE == :A && n == 1
    G[1,2]= -2
    G[2,1] = -2
  end
  if ADE == :D
    @assert n >= 4
    G[1,n] = -1
    G[n,1] = -1
  end
  @assert rank(G) == n
  return -G, kernel(G; side = :left)
end


################################################################################
#
#  Reflections and Weyl group
#
################################################################################

@doc raw"""
    reflection(gram::QQMatrix, v::QQMatrix) -> QQMatrix

Return the matrix representation of the orthogonal reflection in the row vector `v`.
"""
function reflection(gram::MatElem, v::MatElem)
  return _reflection(gram, v)
end

function _reflection(gram::MatElem, v::MatElem)
  gram_v = gram*transpose(v)
  c = (v*gram_v)[1, 1]
  ref = one(gram) - divexact(2*gram_v*v, c)
  @hassert :Lattice 1 v*ref == -v
  @hassert :Lattice 1 ref*gram*transpose(ref) == gram
  return ref
end

# Only the reflection is allocated: the entries of gram*transpose(v) are kept
# on its diagonal until the respective row is filled.
function _reflection(gram::T, v::T) where {T <: Union{ZZMatrix, QQMatrix}}
  n = ncols(gram)
  ref = zero(gram)
  c = zero(base_ring(gram))
  t = zero(base_ring(gram))
  GC.@preserve gram v ref begin
    # g_k = sum_j gram[k, j]*v[j] and c = sum_k g_k*v[k] = v*gram*transpose(v)
    for k in 1:n
      g_k = mat_entry_ptr(ref, k, k)
      for j in 1:n
        addmul!(g_k, mat_entry_ptr(gram, k, j), mat_entry_ptr(v, 1, j))
      end
      addmul!(c, g_k, mat_entry_ptr(v, 1, k))
    end
    iszero(c) && throw(DivideError())
    for k in 1:n
      g_k = mat_entry_ptr(ref, k, k)
      if !is_zero(g_k)
        # ref[k, j] = -2*g_k/c * v[j]
        mul!(t, g_k, -2)
        @req is_divisible_by(t, c) "The reflection must be defined over the base ring"
        divexact!(t, t, c)
        for j in 1:n
          mul!(mat_entry_ptr(ref, k, j), t, mat_entry_ptr(v, 1, j))
        end
      end
      # ref = 1 - 2/c * gram*transpose(v)*v
      add!(g_k, 1)
    end
  end
  @hassert :Lattice 1 v*ref == -v
  @hassert :Lattice 1 ref*gram*transpose(ref) == gram
  return ref
end

################################################################################
#
#  Properties of root lattices
#
################################################################################
@doc raw"""
    coxeter_number(ADE::Symbol, n) -> Int

Return the Coxeter number of the corresponding ADE root lattice.

If ``L`` is a root lattice and ``R`` its set of roots, then the Coxeter number ``h``
is ``|R|/n`` where `n` is the rank of ``L``.

# Examples
```jldoctest
julia> coxeter_number(:D, 4)
6

```
"""
function coxeter_number(ADE::Symbol, n)
  if ADE == :A
    return n+1
  elseif ADE == :D
    return 2*(n-1)
  elseif ADE == :E && n == 6
    return 12
  elseif ADE == :E && n == 7
    return 18
  elseif ADE == :E && n == 8
    return 30
  end
end

@doc raw"""
    highest_root(ADE::Symbol, n) -> ZZMatrix

Return coordinates of the highest root of `root_lattice(ADE, n)`.

# Examples
```jldoctest
julia> highest_root(:E, 6)
[1   2   3   2   1   2]
```
"""
function highest_root(ADE::Symbol, n)
  if ADE == :A
    w = [1 for i in 1:n]
  elseif ADE == :D
    w = vcat([1,1],[2 for i in 3:n-1])
    w = vcat(w,[1])
  elseif ADE == :E && n == 6
    w = [1,2,3,2,1,2]
  elseif ADE == :E && n == 7
    w = [2,3,4,3,2,1,2]
  elseif ADE == :E && n == 8
    w = [2,4,6,5,4,3,2,3]
  end
  w = matrix(ZZ, 1, n, w)
  g = gram_matrix(root_lattice(ADE,n))
  @hassert :Lattice 2 all(0<=i for i in collect(w*g))
  @hassert :Lattice 2 (w*g*transpose(w))[1,1]==2
  return w
end

function _weyl_vector(R::ZZLat)
  weyl = matrix(ZZ,1,rank(R),ones(1,rank(R)))*inv(gram_matrix(R))
  return weyl*basis_matrix(R)
end

function _weyl_vector(s::Symbol, n::Int)
  v = zeros_array(QQ, n)
  if s == :A
    k = div(n, 2)
    if iseven(n)
      j = k
      for i in 1:k
        v[i] = v[n+1-i] = j
        j += (k  - i)
      end
    else
      j = n
      for i in 1:k+1
        v[i] = v[n+1-i] = j
        j += (n  - 2*i)
      end
      v = v//2
    end
  elseif s == :D
    j = 2*n-2
    for i in n:-1:3
      v[i] = j
      j += 2*i-4
    end
    v[1] = v[2] = div(j,2)
    v = v//2
  elseif s == :E
    if n == 6
      v = QQFieldElem[8, 15, 21, 15, 8, 11]
    elseif n == 7
      v = QQFieldElem[17, 33, 48, 75//2, 26, 27//2, 49//2]
    elseif n == 8
      v = QQFieldElem[46, 91, 135, 110, 84, 57, 29, 68]
    end
  end
  return v
end

function _weyl_group_order(s::Symbol, n::IntegerUnion)
  n = ZZ(n)
  if s == :A
    ord = factorial(n+1)
  elseif s == :B
    @assert n>=2
    ord = ZZ(2)^n * factorial(n)
  elseif s == :C
    @assert n>=3
    ord = ZZ(2)^n * factorial(n)
  elseif s == :D
    @assert n>=4
    ord = ZZ(2)^(n-1) * factorial(n)
  elseif s == :E
    @assert 8>=n>=6
    if n == 6
      ord = 51840
    elseif n == 7
      ord = 2903040
    elseif n == 8
      ord = 696729600
    end
  elseif s == :F
    @assert n==4
    ord = 1152
  elseif s == :G
    @assert n==2
    ord = 12
  elseif s == :I
    @assert n==1
    ord = 2
  else
    error("invalid root system")
  end
  return ord
end

function _weyl_group_order(root_types::Vector{Tuple{Symbol, Int}})
  ord = one(ZZ)
  for s in root_types
    mul!(ord, _weyl_group_order(s...))
  end
  return ord
end

function _weyl_group_gens(G::ZZMatrix, fundamental_roots::Vector{ZZMatrix})
  weyl_group_gens = ZZMatrix[]
  for roots in fundamental_roots
    for i in 1:nrows(roots)
      push!(weyl_group_gens, _reflection(G, view(roots, i:i, :)))
    end
  end
  return weyl_group_gens
end

################################################################################
#
#  Root sublattice
#
################################################################################

@doc raw"""
    root_sublattice(L::ZZLat; length = [1, 2]) -> ZZLat

Return the sublattice spanned by the roots of length specified by `length`,
which by default are all roots of length at most $2$, and which must be
a subset of `[1, 2]` with unique entries.

# Examples
```jldoctest
julia> L = integer_lattice(gram = ZZ[1 0 0; 0 2 0; 0 0 3]);

julia> basis_matrix(root_sublattice(L))
[1   0   0]
[0   1   0]

julia> basis_matrix(root_sublattice(L; length = [2]))
[0   1   0]

julia> basis_matrix(root_sublattice(L; length = [1]))
[1   0   0]
```
"""
function root_sublattice(L::ZZLat; length::Vector{Int} = [1, 2], check::Bool=true)
  V = ambient_space(L)
  @req !check || is_integral(L) "L must be integral"
  @req !check || is_definite(L) "L must be definite"
  @req issubset(length, [1, 2]) "Root lengths must be in [1, 2]"
  if rank(L) > 0 && is_negative_entry(gram_matrix(L),1,1)#is_negative_definite(L)
    L = rescale(L,-1; cached=false)
  end
  # it is a bit awkward, because short_vectors(L, lb, ub) is slower than
  # short_vectors(L, ub)
  if Base.length(length) == 2
    sv = short_vectors(L, 2; check=false)
  else
    if length[1] == 1
      sv = short_vectors(L, 1; check=false)
    else
      sv = short_vectors(L, 2, 2; check=false)
    end
  end
  if Base.length(sv) == 0
    BZ = zero_matrix(ZZ, 0, rank(L))
  else
    BZ = _row_span!(first.(sv))
  end
  BQ = BZ*basis_matrix(L)
  return lattice(V, BQ; check=false, is_basis=true)
end


################################################################################
#
#  Root lattice recognition
#
################################################################################

@doc raw"""
    root_lattice_recognition(L::ZZLat)

Return the ADE type of the root sublattice of `L`.

The root sublattice is the lattice spanned by the vectors of squared length
$1$ and $2$.  The odd lattice of rank 1 and determinant $1$ is denoted by
`(:I, 1)`.

Input:

`L` -- a definite and integral $\mathbb{Z}$-lattice.

Output:

Two lists, the first one containing the ADE types
and the second one the irreducible root sublattices.

For more recognizable gram matrices use [`root_lattice_recognition_fundamental`](@ref).

# Examples

```jldoctest
julia> L = integer_lattice(; gram=ZZ[4  0 0  0 3  0 3  0;
                                     0 16 8 12 2 12 6 10;
                                     0  8 8  6 2  8 4  5;
                                     0 12 6 10 2  9 5  8;
                                     3  2 2  2 4  2 4  2;
                                     0 12 8  9 2 12 6  9;
                                     3  6 4  5 4  6 6  5;
                                     0 10 5  8 2  9 5  8])
Integer lattice of rank 8 and degree 8
with gram matrix
[4    0   0    0   3    0   3    0]
[0   16   8   12   2   12   6   10]
[0    8   8    6   2    8   4    5]
[0   12   6   10   2    9   5    8]
[3    2   2    2   4    2   4    2]
[0   12   8    9   2   12   6    9]
[3    6   4    5   4    6   6    5]
[0   10   5    8   2    9   5    8]

julia> R = root_lattice_recognition(L)
([(:A, 1), (:D, 6)], ZZLat[Integer lattice of rank 1 and degree 8, Integer lattice of rank 6 and degree 8])

julia> L = integer_lattice(; gram = QQ[1 0 0  0;
                                       0 9 3  3;
                                       0 3 2  1;
                                       0 3 1 11])
Integer lattice of rank 4 and degree 4
with gram matrix
[1   0   0    0]
[0   9   3    3]
[0   3   2    1]
[0   3   1   11]

julia> root_lattice_recognition(L)
([(:A, 1), (:I, 1)], ZZLat[Integer lattice of rank 1 and degree 4, Integer lattice of rank 1 and degree 4])
```
"""
function root_lattice_recognition(L::ZZLat; check::Bool=true)
  R, ADEs, comp = root_lattice_recognition_fundamental(L)
  return ADEs, comp
end

@doc raw"""
    root_lattice_recognition_fundamental(L::ZZLat)

Return the ADE type of the root sublattice of `L`
as well as the corresponding irreducible root sublattices
with basis given by a fundamental root system.

The type `(:I, 1)` corresponds to the odd unimodular
root lattice of rank 1.

Input:

`L` -- a definite and integral $\mathbb Z$-lattice.

Output:

- the root sublattice, with basis given by a fundamental root system
- the ADE types
- a Vector consisting of the irreducible root sublattices.

# Examples

```jldoctest
julia> L = integer_lattice(gram=ZZ[4  0 0  0 3  0 3  0;
                            0 16 8 12 2 12 6 10;
                            0  8 8  6 2  8 4  5;
                            0 12 6 10 2  9 5  8;
                            3  2 2  2 4  2 4  2;
                            0 12 8  9 2 12 6  9;
                            3  6 4  5 4  6 6  5;
                            0 10 5  8 2  9 5  8])
Integer lattice of rank 8 and degree 8
with gram matrix
[4    0   0    0   3    0   3    0]
[0   16   8   12   2   12   6   10]
[0    8   8    6   2    8   4    5]
[0   12   6   10   2    9   5    8]
[3    2   2    2   4    2   4    2]
[0   12   8    9   2   12   6    9]
[3    6   4    5   4    6   6    5]
[0   10   5    8   2    9   5    8]

julia> R = root_lattice_recognition_fundamental(L);

julia> gram_matrix(R[1])
[2    0    0    0    0    0    0]
[0    2    0   -1    0    0    0]
[0    0    2   -1    0    0    0]
[0   -1   -1    2   -1    0    0]
[0    0    0   -1    2   -1    0]
[0    0    0    0   -1    2   -1]
[0    0    0    0    0   -1    2]

```
"""
function root_lattice_recognition_fundamental(L::ZZLat; check::Bool=true)
  ADE, basis_matrices_wrt_L = _root_lattice_recognition_fundamental(L)
  B = basis_matrix(L)
  ambient_bases = QQMatrix[b*B for b in basis_matrices_wrt_L]
  V = ambient_space(L)
  C = lattice(V, reduce(vcat,ambient_bases; init=zero_matrix(QQ,0,degree(L))); is_basis=true, check=false)
  components = ZZLat[lattice(V,b;is_basis=true, check=false) for b in ambient_bases]
  return C, ADE, components
end


# For sv a set of roots compute the fundamental roots
# where a root is positive iff its first nonzero coefficient is positive
# if the lattice has minimum >1:
function _fundamental_roots(sv::Vector{Tuple{Vector{S},S}}, gram::Matrix{S}) where {S<:Int}
  n = size(gram, 2)
  weyl = zeros(S, n)  # 2*weyl vector
  for (v,q) in sv
    if isone(q)
      weyl .= weyl .+ 2 .*v
    else
      weyl .= weyl .+ v
    end
  end
  weyl_dual = gram*weyl
  return Vector{S}[i for (i,q) in sv if dot(i, weyl_dual)==max(q, 2)]
end

# Roots of norm greater than 2. Let L be the lattice with Gram matrix G. For
# a sublattice K which is mapped to itself by O(L) and m > 0, the vectors v
# of K of norm m with 2 b(v, L) in m ZZ are permuted by O(L) and by their own
# reflections, which preserve L. Having the same norm, they form a root system
# of type ADE rescaled by m/2. Here K is the orthogonal complement of the
# roots found so far, so the systems are orthogonal to each other, and m is
# the smallest diagonal entry of a reduced Gram matrix of K. If v is
# primitive then 2 v/m lies in the dual and has order m or m/2 modulo L, so m
# divides 2 det(L); otherwise this norm is not looked at.
function _append_long_roots!(fundamental_roots::Vector{ZZMatrix}, G::ZZMatrix, GInt::Matrix{Int})
  n = nrows(G)
  d = 2*det(G)
  while true
    R = reduce(vcat, fundamental_roots; init=zero_matrix(ZZ, 0, n))
    K = nrows(R) == 0 ? identity_matrix(ZZ, n) : kernel(G*transpose(R); side=:left)
    nrows(K) == 0 && break
    GK, T = lll_gram_with_transform(K*G*transpose(K))
    mZ = minimum(diagonal(GK))
    is_divisible_by(d, mZ) || break
    # From here on machine integers are used, as in the targeted enumeration.
    # The long roots are optional, so we stop where those do not suffice.
    maximum(abs, GK) < ZZ(2)^(Sys.WORD_SIZE - 2) || break
    m = Int(mZ)
    TK = T*K
    # A vector v of K, in the coordinates of the reduced basis, is the vector
    # w = v*TK of L, and it is a root if 2*G*transpose(w) lies in m ZZ. Only
    # the residues modulo m of A = 2*G*transpose(TK) matter for this; with
    # them the test is exact in machine integers, by the bound below.
    A = Matrix{Int}(map_entries(x -> mod(x, mZ), 2*G*transpose(TK)))
    vectors = __short_vectors(GK, m, m)
    isempty(vectors) && break
    # `maxabs`, since `abs` of the smallest machine integer is negative
    entry = maximum(v -> LatticePartitionBacktrack.maxabs(v[1]), vectors)
    ZZ(nrows(K)) * m * entry < typemax(Int) || break
    roots = Tuple{Vector{Int}, Int}[]
    fits_Int = true
    for (v, _) in vectors
      all(x -> iszero(mod(x, m)), A*v) || continue
      w = matrix(ZZ, 1, length(v), v) * TK
      fits_Int = all(x -> fits(Int, x), w)
      fits_Int || break
      push!(roots, (Int[Int(w[1, j]) for j in 1:n], m))
    end
    fits_Int || break
    isempty(roots) && break
    # `_fundamental_roots` compares scalar products of a root with twice the
    # Weyl vector, which are at most 2 * m * length(roots) in absolute value.
    2 * ZZ(m) * length(roots) < typemax(Int) || break
    append!(fundamental_roots, (matrix(ZZ, 1, n, r) for r in _fundamental_roots(roots, GInt)))
  end
  return fundamental_roots
end


# return the root types of the root sublattice of L
# and the basis matrices with respect to the basis of L
function _root_lattice_recognition_fundamental(L::ZZLat, fundamental_roots::Vector{ZZMatrix})
  G, d = _integral_split_gram(L)
  @assert isone(d)
  comp = _connected_components_graph!(fundamental_roots, G)
  types = Tuple{Symbol,Int}[]
  basis_matrices = ZZMatrix[]
  for c in comp
    g = c*G*transpose(c)
    g[1,1] < 0 && (g = -g) # negative definite lattices
    g[1,1] > 2 && (g = divexact(2*g, g[1,1])) # roots of norm > 2
    ADE, perm = find_permutaton_and_ADE_type(g)
    push!(types, (ADE, nrows(c)))
    push!(basis_matrices, c[perm,:])
  end
  sp = sortperm(types; lt=(a,b) -> a[1] < b[1] || a[1] == b[1] && a[2] < b[2])
  return types[sp], basis_matrices[sp]
end

# If the vectors of norm at most 2 with respect to the Gram matrix of `L` are
# known, up to sign and as returned by `__short_vectors`, they can be given
# as `sv2`.
function _root_lattice_recognition_fundamental(L::ZZLat; do_lll::Bool=true, via_sum::Bool=false, sv2=nothing)
  G, d = _integral_split_gram(L)
  if nrows(G)==0
    return Tuple{Symbol,Int}[],ZZMatrix[]
  end
  d > 1 && error("lattice not integral")
  if G[1,1]<0
    G = -G
  end
  ma = maximum(diagonal(G))
  lll_flag = sv2 === nothing && !get_attribute(L, :is_lll_reduced, false) && do_lll && ma>6
  if lll_flag
    G, T = lll_gram_with_transform(G)
  end
  _short_vec = sv2 === nothing ? __short_vectors(G, nothing, 2) : sv2
  GInt = _int_matrix_with_overflow(G, ZZ())
  _short_vec1 = [i[1] for i in _short_vec if isone(i[2])]
  _short_vec1_dual = [GInt*i for i in _short_vec1]
  _short_vec2 = [i for i in _short_vec if i[2]==2 && all(iszero(dot(x,i[1])) for x in _short_vec1_dual)]  # we don't want B and C root types and so we split the part generated by -1 roots

  fundamental_roots = ZZMatrix[matrix(ZZ, 1, rank(L), i) for i in append!(_short_vec1,_fundamental_roots(_short_vec2, GInt))]
  if lll_flag
    fundamental_roots = ZZMatrix[i*T for i in fundamental_roots]
  end
  return _root_lattice_recognition_fundamental(L, fundamental_roots)
end

@doc raw"""
    ADE_type(G::MatrixElem) -> Tuple{Symbol,Int64}

Return the type of the irreducible root lattice
with gram matrix `G`.

See also [`root_lattice_recognition`](@ref).

# Examples
```jldoctest
julia> Hecke.ADE_type(gram_matrix(root_lattice(:A,3)))
(:A, 3)
```
"""
function ADE_type(G::MatrixElem)
  r = rank(G)
  d = abs(det(G))
  if r == 1 && d == 1
    return (:I, 1)
  end
  if r == 8 && d==1
    return (:E, 8)
  end
  if r == 7 && d == 2
    return (:E, 7)
  end
  if r == 6 && d ==3
    return (:E, 6)
  end
  if d == r + 1
    return (:A, r)
  end
  if d == 4
    return (:D, r)
  end
  error("Not a definite root lattice")
end

# Given the gram matrix of an ADE fundamental root system
# Return A D or E and the permutation I with
# g[I,I] being the "standard" numbering of an ADE graph as in root_lattice
# if we ever change the standard ordering this code will stop working
function find_permutaton_and_ADE_type(H::MatrixElem)
  if nrows(H)==1
    @assert !is_zero_entry(H,1,1)
    if is_one(H[1,1])
      return :I, [1]
    end
    return :A, [1]
  end
  r = nrows(H)
  isoftypeAn = true
  isoftypeEn = false
  exceptional_number = 0
  if 6 ≤ r ≤ 8
    isoftypeEn = true
  end
  path = zeros(Int, 2*r-1)
  path[r] = 1
  position = r
  neighbor = zeros(Int, 3)
  i = 2
  z = 1
  while i ≤ r
    if !is_zero_entry(H,i,1)
      neighbor[z] = i
      z += 1
    end
    i += 1
  end
  pivot1 = neighbor[1]
  pivot2 = neighbor[2]
  last_visited1 = 1
  last_visited2 = 1
  if neighbor[2] == 0
    neighborneighborcount = 0
    tmpnumber = neighbor[1]
    i = 1
    while i ≤ r
      if !is_zero_entry(H,i,tmpnumber)
        neighborneighborcount += 1
      end
      i += 1
    end
    if neighborneighborcount == 4
      isoftypeAn = false
      exceptional_number = 1
      path[r] = tmpnumber
      i = 1
      z = 1
      while i ≤ r
        if !is_zero_entry(H,i,tmpnumber)
          if i ≠ tmpnumber
            neighbor[z] = i
            z += 1
          end
        end
        i += 1
      end
      if neighbor[3] == 1
        pivot1 = neighbor[1]
        pivot2 = neighbor[2]
      elseif neighbor[2] == 1
        pivot1 = neighbor[1]
        pivot2 = neighbor[3]
      else
        pivot1 = neighbor[3]
        pivot2 = neighbor[2]
      end
      neighbor[3] = 0
      last_visited1 = tmpnumber
      last_visited2 = tmpnumber
    end
  end
  if neighbor[3] ≠ 0
    isoftypeAn = false
    exceptional_neighbor_index = 0
    for j in 1:3
      tmpnumber = neighbor[j]
      neighborneighborcount = 0
      i = 1
      while i ≤ r
        if !is_zero_entry(H,i,tmpnumber)
          neighborneighborcount += 1
        end
        i += 1
      end
      if neighborneighborcount == 2
        exceptional_neighbor_index = j
        break
      end
    end
    exceptional_number = neighbor[exceptional_neighbor_index]
    if exceptional_neighbor_index == 1
      pivot1 = neighbor[3]
    elseif exceptional_neighbor_index == 2
      pivot2 = neighbor[3]
    end
    neighbor[3] = 0
  end
  while true
    position -= 1
    path[position] = pivot1
    neighbor[1] = 0
    neighbor[2] = 0
    i = 1
    z = 1
    while i ≤ r
      if !is_zero_entry(H, i, pivot1)
        if i ≠ pivot1
          neighbor[z] = i
          z += 1
        end
      end
      i += 1
    end
    if neighbor[2] == 0
      break
    end
    if neighbor[3] ≠ 0
      isoftypeAn = false
      neighborneighborcount = 0
      tmpnumberisneighbor1 = (neighbor[1] == last_visited1)
      tmpnumber = tmpnumberisneighbor1 ? neighbor[2] : neighbor[1]
      i = 1
      while i ≤ r
        if !is_zero_entry(H,i,tmpnumber)
          neighborneighborcount += 1
        end
        i += 1
      end
      if neighborneighborcount == 2
        exceptional_number = tmpnumber
      else
        if tmpnumberisneighbor1
          exceptional_number = neighbor[3]
        else
          exceptional_number = (neighbor[2] == last_visited1) ? neighbor[3] : neighbor[2]
        end
      end
      if neighbor[1] == last_visited1
        last_visited1 = pivot1
        if neighbor[2] == exceptional_number
          pivot1 = neighbor[3]
        else
          pivot1 = neighbor[2]
        end
      elseif neighbor[2] == last_visited1
        last_visited1 = pivot1
        if neighbor[1] == exceptional_number
          pivot1 = neighbor[3]
        else
          pivot1 = neighbor[1]
        end
      else
        last_visited1 = pivot1
        if neighbor[1] == exceptional_number
          pivot1 = neighbor[2]
        else
          pivot1 = neighbor[1]
        end
      end
      neighbor[3] = 0
    else
      if neighbor[1] == last_visited1
        last_visited1 = pivot1
        pivot1 = neighbor[2]
      else
        last_visited1 = pivot1
        pivot1 = neighbor[1]
      end
    end
  end
  if pivot2 ≠ 0
    position = r
    while true
      position += 1
      path[position] = pivot2
      neighbor[1] = 0
      neighbor[2] = 0
      i = 1
      z = 1
      while i ≤ r
        if !is_zero_entry(H, i, pivot2)
          if i ≠ pivot2
            neighbor[z] = i
            z += 1
          end
        end
        i += 1
      end
      if neighbor[2] == 0
        break
      end
      if neighbor[3] ≠ 0
        isoftypeAn = false
        neighborneighborcount = 0
        tmpnumberisneighbor1 = (neighbor[1] == last_visited2)
        tmpnumber = tmpnumberisneighbor1 ? neighbor[2] : neighbor[1]
        i = 1
        while i ≤ r
          if !is_zero_entry(H,i,tmpnumber)
            neighborneighborcount += 1
          end
          i += 1
        end
        if neighborneighborcount == 2
          exceptional_number = tmpnumber
        else
          if tmpnumberisneighbor1
            exceptional_number = neighbor[3]
          else
            exceptional_number = (neighbor[2] == last_visited2) ? neighbor[3] : neighbor[2]
          end
        end
        if neighbor[1] == last_visited2
          last_visited2 = pivot2
          if neighbor[2] == exceptional_number
            pivot2 = neighbor[3]
          else
            pivot2 = neighbor[2]
          end
        elseif neighbor[2] == last_visited2
          last_visited2 = pivot2
          if neighbor[1] == exceptional_number
            pivot2 = neighbor[3]
          else
            pivot2 = neighbor[1]
          end
        else
          last_visited2 = pivot2
          if neighbor[1] == exceptional_number
            pivot2 = neighbor[2]
          else
            pivot2 = neighbor[1]
          end
        end
        neighbor[3] = 0
      else
        if neighbor[1] == last_visited2
          last_visited2 = pivot2
          pivot2 = neighbor[2]
        else
          last_visited2 = pivot2
          pivot2 = neighbor[1]
        end
      end
    end
  end
  path = path[findfirst(!isequal(0),path):end]
  path = path[1:findfirst(isequal(0),path)-1]
  if isoftypeAn
    return :A, path
  elseif isoftypeEn
    if !(is_zero_entry(H, path[3], exceptional_number) && is_zero_entry(H, path[end-2], exceptional_number))
      if is_zero_entry(H, path[end-2], exceptional_number)
        push!(path, exceptional_number)
      else
        pushfirst!(path, exceptional_number)
        reverse!(path)
      end
      return :E, path
    end
  end
  if is_zero_entry(H, path[2], exceptional_number)
    push!(path, exceptional_number)
    reverse!(path)
  else
    pushfirst!(path, exceptional_number)
  end
  return :D, path
end

################################################################################
#
#  Linear Algebra helpers
#
################################################################################
# For all i
# replace x[i] by -x[i] if its first non-zero coefficient is negative.
function _canonicalize_with_data!(x::Union{Vector, LinearAlgebra.Adjoint})
  length(x)==0 && return x, 1
  i = 1
  sign = 1
  while i<length(x) && iszero(x[i])
    i = i+1
  end
  if is_negative(x[i])
    sign = -1
    x.= neg!.(x)
  end
  return x, sign
end

_canonicalize!(x::Union{Vector, LinearAlgebra.Adjoint}) = _canonicalize_with_data!(x)[1]

function _canonicalize!(x::MatElem)
  for i in eachindex(x)
    if !is_zero_entry(x, i[1], i[2])
      if is_negative(x[i])
        neg!(x)
      end
      break
    end
  end
  return x
end

function _find_minimal_indices(V::Vector{Vector{S}})::Vector{Int} where {S}
  level_dict = Dict{Int, Vector{Tuple{S, Int}}}()
  for (j, v) in enumerate(V)
    i = findfirst(!iszero, v)
    @assert v[i] > 0
    push!(get!(level_dict, i, Tuple{S,Int}[]), (v[i], j))
  end
  result = Int[]
  for pairs in values(level_dict)
    mi, idx = findmin(first, pairs)
    push!(result, pairs[idx][2])
  end
  sort!(result)
  return result
end

# For sv a set of roots compute the fundamental roots
# where a root is positive iff its first nonzero coefficient is positive.
function _fundamental_roots_naive!(sv::Vector{S}) where {S}
  fundamental = S[]
  if isempty(sv)
    return fundamental
  end
  _canonicalize!.(sv)
  sort!(sv)
  J = _find_minimal_indices(sv)
  n = length(first(sv))
  B = zero_matrix(ZZ, length(J), n)
  reverse!(J)
  for i in 1:length(J)
    v = sv[J[i]]
    push!(fundamental, v)
    for j in 1:n
      B[i,j] = v[j]
    end
  end
  reverse!(J)
  deleteat!(sv, J)
  tmp = zero_matrix(ZZ, 1, n)
  for v in sv
    for i in 1:n
      tmp[1, i] = v[i]
    end
    reduce_mod_hnf_ur!(tmp, B)
    if iszero(tmp)
      continue
    else
      B = vcat(B, tmp)
      hnf!(B)
      push!(fundamental, v)
    end
  end
  return fundamental
end

function _bound_entry(v::Vector{S}) where {S}
  s = zero(Int)
  for x in v
    s = max(s, nbits(x))
  end
  # so largest entry <= 2^s
  if s == 1
    # this can only be possible if all entries are in {-1,0, 1}, so bounded by 2^0
    return 0
  end
  return s
end

# Assumes that B = A[1:r, :]  is rref
# reduces A[r + 1:r + 1] modulo B
# pivs = pivot elements of each row
# pure = pure[i] == true means that A[i, :] is the pivs[i]-th unit vector
# dirty = true means that pivs and pure have to be recomputed
function _reduce_modulo_rref(A::fpMatrix, r, pivs::Vector, pure::Vector, dirty::Bool = true)
  c = ncols(A)
  l = r + 1
  have_pivs = !dirty
  _zero = zero(base_ring(A))
  for i in 1:r
    if have_pivs
      ind = @inbounds pivs[i]
      purerow = @inbounds pure[i]
    else
      ind = 1
      while ind <= c && is_zero(@inbounds A[i, ind])
        ind += 1
      end
      pivs[i] = ind
      # check if pure
      purerow = true
      for j in ind+1:c
        if !is_zero(@inbounds A[i, j])
          purerow = false
          break
        end
      end
      @inbounds pure[i] = purerow
    end
    w1ind = @inbounds A[l, ind]
    if iszero(w1ind)
      continue
    end
    if purerow
      @inbounds A[l, ind] = _zero
      continue
    end
    mult = divexact(w1ind, @inbounds A[i, ind])
    @inbounds A[l, ind] = _zero
    for k = ind+1:c
      x = @inbounds A[i, k]
      if !iszero(c)
        @inbounds A[l, k] -= mult * x
      end
    end
  end
  return is_zero_row(A, l)
end

function _reduce_modulo_rref(A::FpMatrix, r, pivs, pure, dirty::Bool = true)
  rref!(A)
  return is_zero_row(A, r + 1)
end
