# return all characteristic vectors up to sign
# unfortunately still to many for a fast graph hash
# at least in higher rank
# the idea follows https://arxiv.org/pdf/2004.14022
"""
    _characteristic_vectors(L::ZZLat) -> Vector{ZZMatrix}

Return a set of characteristic vectors of ``L`` up to sign.

We follow ideas of Sikirić, Haensch, Voight and van Woerden [SHVW20](@cite).

!!! note
    We do not give any guarantees that the characteristic vector set stays the same
    between different versions of Hecke.
"""
function _characteristic_vectors(L::ZZLat)
  G, _ = _integral_split_gram(L)
  return _characteristic_vectors(G[1, 1] < 0 ? -G : G)
end

# Given a matrix `S` whose rows are linearly independent, let `P` be the
# primitive closure of their span in `ZZ^n`. Return a basis of `P`, vectors
# which complete it to a basis of `ZZ^n`, and the index of the span in `P`.
function _adapted_basis(S::ZZMatrix)
  r, n = nrows(S), ncols(S)
  # With `U*transpose(S)` in Hermite normal form, the last `n - r` rows of
  # `U` are a basis `K` of the vectors `x` with `S*transpose(x) = 0`, and
  # the index is the determinant of the non-zero rows.
  H, U = hnf_with_transform(transpose(S))
  index = prod(H[i, i] for i in 1:r)
  r == n && return identity_matrix(ZZ, n), zero_matrix(ZZ, 0, n), index
  # `P` consists of the `y` with `K*transpose(y) = 0`. The rows of `K` are
  # part of a basis of `ZZ^n`, so the Hermite normal form `V*transpose(K)`
  # is the identity matrix above zero rows: the last `r` rows of `V` are a
  # basis of `P`, and `V` is unimodular.
  _, V = hnf_with_transform(transpose(U[(r + 1):n, :]))
  return V[(n - r + 1):n, :], V[1:(n - r), :], index
end

# `f(Int)`, or `f(ZZRingElem)` if a number does not fit into an `Int` on the
# way. For an enumeration of vectors with entries of the given type, machine
# integers are faster, but one of the vectors which are enumerated may not
# fit although those which are asked for do.
function _int_or_big(f)
  try
    return f(Int)
  catch e
    e isa InexactError || rethrow()
    return f(ZZRingElem)
  end
end

# the vectors `_int_or_big(f)` as rows of length `n`
_rows_int_or_big(f, n::Int) =
  ZZMatrix[matrix(ZZ, 1, n, v) for v in _int_or_big(f)]

# The same for the lattice with the positive definite Gram matrix `G`; the
# vectors are given by their coordinates. If there are more than `cap` of
# them, `nothing` is returned. This also happens if a coset of the span of
# the shortest vectors in its primitive closure has more than `cap` vectors
# of minimal norm, although only one of `v` and `-v` is returned.
function _characteristic_vectors(G::ZZMatrix, cap::Int = typemax(Int))
  n = nrows(G)
  # the shortest vectors
  cv = _rows_int_or_big(n) do T
    _shortest_vectors_gram(FinckePohstInt, G; elem_type = T)[2]
  end
  length(cv) > cap && return nothing
  # `S1` spans the shortest vectors and `P1` is its primitive closure
  S1 = _row_span!(cv)
  r = nrows(S1)
  BP, C, index = _adapted_basis(S1)
  if !isone(index)
    # the vectors of minimal norm of the non-trivial cosets of `P1/S1`
    M = solve(BP, S1; side=:left)
    Mi = inv(change_base_ring(QQ, M))
    LS1 = integer_lattice(; gram = S1*G*transpose(S1), cached = false,
                          check = false)
    done = Set{FinGenAbGroupElem}()
    for a in abelian_group(M)
      -a in done && continue
      iszero(a) && continue
      push!(done, a)
      aL = a.coeff*BP
      v = (change_base_ring(QQ, a.coeff)*Mi)[1, :]
      js = _rows_int_or_big(r) do T
        _closest_vectors(LS1, v, T; check=false, limit=cap)[2]
      end
      length(js) > cap && return nothing
      tmp = ZZMatrix[aL - j*S1 for j in js]
      # if `a` is 2-torsion, then its coset is preserved by negation and the
      # vectors of minimal norm in it come in pairs `w`, `-w`
      iszero(a + a) && unique!(map!(_canonicalize!, tmp, tmp))
      append!(cv, tmp)
    end
  end
  length(cv) > cap && return nothing
  r == n && return cv

  # The remaining characteristic vectors are the lifts of minimal norm of
  # the characteristic vectors of the projection `L2` of the lattice to the
  # orthogonal complement of `P1`. A reduced basis of `P1` speeds up the
  # closest vector problems.
  GP, T = lll_gram_with_transform(BP*G*transpose(BP))
  BP = T*BP
  # `x -> x*GB*N/den` are the coordinates of the projection to `P1`, and
  # `pr/den` is the projection to its orthogonal complement. The vectors `C`
  # project to a basis of `L2`. The projection is self-adjoint, so the Gram
  # matrix of this basis is `C*pr*G*C^t/den`; the characteristic vectors do
  # not depend on the scale.
  N, den = pseudo_inv(GP)
  GB = G*transpose(BP)
  pr = den*identity_matrix(ZZ, n) - GB*N*BP
  G2 = C*pr*G*transpose(C)
  G2, T = lll_gram_with_transform(divexact(G2, content(G2)))
  cv2 = _characteristic_vectors(G2, cap)
  cv2 === nothing && return nothing
  # vectors of the lattice projecting to the characteristic vectors of `L2`
  lifts = reduce(vcat, cv2)*(T*C)
  W = lifts*GB*N
  LP1 = integer_lattice(; gram = GP, cached = false, check = false)
  # A lift `x` is only determined modulo `P1`. Those of minimal norm are the
  # `x - j*BP` for the vectors `j` of `P1` closest to the projection of `x`,
  # which has the coordinates `w = W[k, :]/den`. They only depend on `w`
  # modulo `P1`, so each closest vector problem is solved only once, for
  # the fractional part of `w`.
  closest = Dict{Vector{ZZRingElem}, Vector{ZZMatrix}}()
  q = zero_matrix(ZZ, 1, r)
  for k in 1:nrows(lifts)
    f = ZZRingElem[mod(W[k, j], den) for j in 1:r]
    for j in 1:r
      q[1, j] = divexact(W[k, j] - f[j], den)
    end
    x = lifts[k:k, :] - q*BP
    if all(is_zero, f)
      # the projection of `x` to the complement lies in the lattice
      push!(cv, x)
      length(cv) > cap && return nothing
      continue
    end
    js = get!(closest, f) do
      w = QQFieldElem[QQ(a, den) for a in f]
      _rows_int_or_big(r) do T
        _closest_vectors(LP1, w, T; check=false, limit=cap)[2]
      end
    end
    length(js) > cap && return nothing
    append!(cv, ZZMatrix[x - j*BP for j in js])
    length(cv) > cap && return nothing
  end
  return cv
end


# for testing purposes
_reduce_characteristic_vectors(cv_set::Vector{ZZMatrix}, L::ZZLat) = _reduce_characteristic_vectors(_convert_cv_set_to_int(cv_set, _integral_split_gram(L)[1]), L)

function _reduce_characteristic_vectors(cv_set::Vector{Matrix{Int}}, L::ZZLat)
  gram, d = _integral_split_gram(L)
  @assert isone(d)
  # the fundamental roots of `L`, already in the coordinates of `L`
  _, components = _root_lattice_recognition_fundamental(L)
  A_lat = reduce(vcat, components; init=zero_matrix(ZZ, 0, rank(L)))
  v_i = Matrix{Int}(undef, 1, number_of_columns(gram))
  t_i = Matrix{Int}(undef, number_of_rows(gram), 1)
  w_i = Matrix{Int}(undef, 1, 1)
  tmp = ZZ(0)
  gram_int = _int_matrix_with_overflow(gram, tmp)
  A_lat_int = _int_matrix_with_overflow(A_lat, tmp)
  fundamental_roots = [reshape(A_lat_int[i, :], :, 1) for i in 1:number_of_rows(A_lat_int)]
  res::Vector{Matrix{Int}} = []
  for v in cv_set
    AbstractAlgebra.LinearAlgebra.mul!(v_i, v, gram_int)
    AbstractAlgebra.LinearAlgebra.mul!(w_i, v_i, AbstractAlgebra.LinearAlgebra.transpose!(t_i, v))
    if w_i[1] == 1 || w_i[1] == 2
      continue
    end
    in_chamber = true
    for f_root in fundamental_roots
      AbstractAlgebra.LinearAlgebra.mul!(w_i, v_i, f_root)
      if w_i[1] < 0
        in_chamber = false
        break
      end
    end
    if in_chamber
      push!(res, v)
    end
  end
  for f_root in fundamental_roots
    push!(res, f_root')
  end
  return res
end

# The vectors `cv_set` as matrices of machine integers, or `nothing` if their
# norms with respect to `gram` are too large for that. Entries which do not
# fit are an error: unlike the norms, they depend on the basis.
function _try_convert_cv_set_to_int(cv_set::Vector{ZZMatrix}, gram::ZZMatrix)
  tmp = ZZ(0)
  n = ZZ(0)
  d = number_of_columns(gram)
  # The norms are at most d^2 * max|gram| * max|entry|^2. They are only
  # computed if this bound does not show that they are small enough.
  entry = maximum(v -> maximum(abs, v), cv_set; init = ZZ(0))
  if ZZ(d)^2 * maximum(abs, gram) * entry^2 >= typemax(Int)
    tmp1 = zero_matrix(ZZ, 1, d)
    tmp2 = zero_matrix(ZZ, number_of_rows(gram), 1)
    tmp3 = zero_matrix(ZZ, 1, 1)
    for v in cv_set
      tmp1 = mul!(tmp1, v, gram)
      tmp3 = mul!(tmp3, tmp1, transpose!(tmp2, v))
      n = max(n, tmp3[1])
    end
  end
  # we use Cauchy-Schwarz to check if char vector inner products are small enough to be converted to Int.
  # As we need at least w_max+1 and w_max+2 weights further, we need to lower bound by -2.
  n-2 < ZZ(typemax(Int)) || return nothing
  # the entries can be large although the norms are small
  all(LatticePartitionBacktrack.fits_int, cv_set) ||
    throw(OverflowError("The characteristic vectors have too large entries to be converted to Int."))
  return [_int_matrix_with_overflow(v, tmp) for v in cv_set]
end

function _convert_cv_set_to_int(cv_set::Vector{ZZMatrix}, gram::ZZMatrix)
  cv_set_int = _try_convert_cv_set_to_int(cv_set, gram)
  cv_set_int === nothing &&
    throw(OverflowError("The characteristic vectors have to large inner products to be converted to Int."))
  return cv_set_int
end

################################################################################
#
#  Minuscule vectors of root lattices
#
################################################################################

# Let `R` be a root lattice with a fixed fundamental system of roots
# `a_1,...,a_n` and let `c` be a class of the discriminant group `R^vee/R`.
# The vectors of minimal norm of `c` lying in the closed fundamental Weyl
# chamber are called the minuscule vectors of `c`. Since the Weyl group `W(R)`
# acts trivially on `R^vee/R` and the closed fundamental chamber is a
# fundamental domain for its action, they represent the vectors of minimal
# norm of `c` up to the action of `W(R)`. Solving a closest vector problem in
# `R` for a vector of `R^vee` therefore amounts to a table lookup, as long as
# we are only interested in the solutions up to the Weyl group.
#
# We describe a vector `v` of `R^vee` by its weight coordinates
# `g = (v.a_1,...,v.a_n)` in `ZZ^n`, that is, if a_1',...,a_n' is the dual basis then g = sum_i (v.a_i) a_i'
# Two such vectors lie in the same class of
# `R^vee/R` if and only if they have the same `g*adj mod d`, where `d` is the
# order of `R^vee/R` and `adj = d*C^-1` for `C` the Cartan matrix, that is to
# say the gram matrix of `a_1,...,a_n`.
struct _MinusculeTable
  d::Int                                                    # order of `R^vee/R`
  adj::Matrix{Int}                                          # `d*C^-1`
  data::Dict{Vector{Int},Tuple{Vector{Int},QQFieldElem}}    # class -> minuscule vector and its norm
end

_minuscule_class(g::AbstractVector{Int}, adj::Matrix{Int}, d::Int) = Int[mod(sum(g[k]*adj[k, j] for k in 1:length(g)), d) for j in 1:length(g)]

# The minuscule table of the irreducible root lattice of type `(t, k)`. In the
# weight coordinates above the fundamental weight `omega_i` is the `i`-th
# standard basis vector, and every non-trivial class of `R^vee/R` is
# represented by exactly one `omega_i` with `i` a minuscule node, that is to
# say a node whose coefficient in the highest root is one. So the minuscule
# vectors are the standard basis vectors of the minuscule nodes together with
# the zero vector for the trivial class, and all we have to record here is `d`
# and `adj`. The numbering of the nodes is the one of `root_lattice`, in which
# the diagram of `:D` is `1 - 3 - 4 - ... - k` with `2` attached to `3`, and
# the one of `:E` is `1 - 2 - ... - (k-1)` with `k` attached to `3`.
function _minuscule_table(t::Symbol, k::Int)
  if t === :A
    d = k + 1
    adj = Int[min(i, j)*(k + 1 - max(i, j)) for i in 1:k, j in 1:k]
  elseif t === :D && k >= 4
    # `1` and `2` are the spin nodes, attached to the tail `3 - 4 - ... - k`
    d = 4
    adj = zeros(Int, k, k)
    for i in 3:k, j in 3:k
      adj[i, j] = 4*(k + 1 - max(i, j))
    end
    for i in 1:2, j in 3:k
      adj[i, j] = adj[j, i] = 2*(k + 1 - j)
    end
    adj[1, 1] = adj[2, 2] = k
    adj[1, 2] = adj[2, 1] = k - 2
  elseif t === :E && k == 6
    d = 3
    adj = Int[4  5  6  4  2  3;
              5 10 12  8  4  6;
              6 12 18 12  6  9;
              4  8 12 10  5  6;
              2  4  6  5  4  3;
              3  6  9  6  3  6]
  elseif t === :E && k == 7
    d = 2
    adj = Int[4  6  8  6  4  2  4;
              6 12 16 12  8  4  8;
              8 16 24 18 12  6 12;
              6 12 18 15 10  5  9;
              4  8 12 10  8  4  6;
              2  4  6  5  4  3  3;
              4  8 12  9  6  3  7]
  elseif t === :E && k == 8
    d = 1
    adj = Int[ 4  7 10  8  6  4  2  5;
               7 14 20 16 12  8  4 10;
              10 20 30 24 18 12  6 15;
               8 16 24 20 15 10  5 12;
               6 12 18 15 12  8  4  9;
               4  8 12 10  8  6  3  6;
               2  4  6  5  4  3  2  3;
               5 10 15 12  9  6  3  8]
  else
    error("($t, $k) is not an irreducible root lattice of type ADE")
  end
  marks = highest_root(t, k)
  data = Dict{Vector{Int},Tuple{Vector{Int},QQFieldElem}}(zeros(Int, k) => (zeros(Int, k), QQ(0)))
  for i in 1:k
    isone(marks[1, i]) || continue
    w = zeros(Int, k)
    w[i] = 1
    data[_minuscule_class(w, adj, d)] = (w, QQ(adj[i, i], d))
  end
  @assert length(data) == d
  return _MinusculeTable(d, adj, data)
end

# The tables of the irreducible components of a root lattice, the components
# being given by their ADE `types` and `ranges`. The table of a component
# depends only on its ADE type, since its fundamental roots come out of
# `_root_lattice_recognition_fundamental` in the standard numbering, so that
# the Cartan matrix of a component of type `(t, k)` is the one of
# `root_lattice(t, k)`.
function _minuscule_tables_of(types::Vector{Tuple{Symbol,Int}}, ranges::Vector{UnitRange{Int}})
  return Tuple{UnitRange{Int},_MinusculeTable}[(r, _minuscule_table(t...)) for (t, r) in zip(types, ranges)]
end

# The weight coordinates of the minuscule vector of the class of the vector
# with weight coordinates `g`, together with its norm. Both the closed
# fundamental chamber and the discriminant group are direct products over the
# irreducible components, so that we may work component by component.
function _minuscule_vector(D::Vector{Tuple{UnitRange{Int},_MinusculeTable}}, g::ZZMatrix)
  gd = zeros(Int, ncols(g))
  nrm = QQ(0)
  tmp = ZZ()
  for (r, t) in D
    class = Int[Int(mod(getindex!(tmp, g, 1, j), UInt(t.d))) for j in r]
    w, s = t.data[_minuscule_class(class, t.adj, t.d)]
    gd[r] = w
    nrm = add!(nrm, s)
  end
  return gd, nrm
end

# The vector of minimal norm of the coset `v + R` lying in the closed
# fundamental chamber, where `gd` are the weight coordinates of the minuscule
# vector of its class. It is the sum of the projection of `v` to the
# orthogonal complement of `R` and of that minuscule vector. Here `w` is `dd`
# times the projection, which is overwritten by the result, and `dweights[i]`
# is `dd` times the `i`-th fundamental weight of `R` in the coordinates of
# `L`, for `dd` as in `_dual_weights`.
function _minuscule_translate!(w::ZZMatrix, gd::Vector{Int},
                               dweights::Vector{ZZMatrix}, dd::ZZRingElem)
  for i in 1:length(gd)
    is_zero(gd[i]) || addmul!(w, dweights[i], gd[i])
  end
  return divexact!(w, w, dd)
end

# `dd*C^-1*roots` for `dd` the least common multiple of the `d` of the
# components, that is to say `dd` times the fundamental weights of `R` in the
# coordinates of `L`. We assemble it from the `adj` of the components rather
# than inverting the Cartan matrix.
function _dual_weights(D::Vector{Tuple{UnitRange{Int},_MinusculeTable}}, roots::ZZMatrix)
  dd = reduce(lcm, ZZ(t.d) for (_, t) in D)
  A = block_diagonal_matrix(ZZMatrix[divexact(dd, t.d)*matrix(ZZ, t.adj) for (_, t) in D])
  return A*roots, dd
end

# The fundamental roots of the root systems of vectors of norm greater than 2
# of the lattice `L` with Gram matrix `G`, given its fundamental roots of
# norm 2. Let `K` be the orthogonal complement of the roots found so far and
# `m` its minimum. The vectors `v` of `K` of norm `m` with `2 b(v, L)` in
# `m ZZ` are permuted by `O(L)` and by their own reflections, which preserve
# `L`. Having the same norm, they form a root system of type ADE rescaled by
# `m/2`, which is orthogonal to the roots found before. If there are such
# vectors, their fundamental roots are added and the step is repeated. If `v`
# is primitive then `2 v/m` lies in the dual and has order `m` or `m/2`
# modulo `L`, so `m` divides `2 det(L)`; otherwise this norm is not looked at.
#
# The roots only depend on `L`, and the fundamental ones on the choice of a
# Weyl chamber. `_append_long_roots!` reads the minimum off a reduced basis
# and gives up if machine integers do not suffice, so that its result
# depends on the basis.
function _long_fundamental_roots(G::ZZMatrix, fundamental_roots::Vector{ZZMatrix})
  n = nrows(G)
  d = 2*det(G)
  R = isempty(fundamental_roots) ? zero_matrix(ZZ, 0, n) :
                                   reduce(vcat, fundamental_roots)
  long = ZZMatrix[]
  while d > 2 && nrows(R) < n
    K = nrows(R) == 0 ? identity_matrix(ZZ, n) : kernel(G*transpose(R); side=:left)
    GK, T = lll_gram_with_transform(K*G*transpose(K))
    K = T*K
    # The minimum of `K` is at most `m0`. If `m0` does not divide `d`, then
    # the minimum only matters if it is smaller.
    m0 = minimum(diagonal(GK))
    bound = is_divisible_by(d, m0) ? m0 : m0 - 1
    vectors = _int_or_big() do T
      T === Int && LatticePartitionBacktrack.fits_int(GK) ?
        __short_vectors(GK, nothing, bound) :
        _short_vectors_gram_integral(Vector, GK, ZZ(0), bound, ZZRingElem)
    end
    isempty(vectors) && break
    m = ZZ(minimum(last, vectors))
    is_divisible_by(d, m) || break
    # the shortest vectors `v` of `K` as rows, in the coordinates of `K`; the
    # scalar products of `v` with `L` are `v*K*G`
    V = transpose(matrix(ZZ, reduce(hcat, [v for (v, l) in vectors if l == m])))
    P = reduce_mod(V*reduce_mod(2*K*G, m), m)
    # one of `v` and `-v` for each root `v`, namely the one whose first
    # non-zero entry is positive: these are the positive roots of a chamber
    positive = ZZMatrix[_canonicalize!(V[i:i, :]*K)
                        for i in 1:nrows(V) if is_zero_row(P, i)]
    isempty(positive) && break
    # a positive root is fundamental if and only if its scalar product with
    # the sum of the positive roots is its norm
    rho = G*transpose(sum(positive))
    simple = ZZMatrix[w for w in positive if (w*rho)[1, 1] == m]
    append!(long, simple)
    R = vcat(R, reduce(vcat, simple))
  end
  return long
end

################################################################################
#
#  Reduced characteristic vectors
#
################################################################################

# Return the reduced characteristic vector set of `L`, that is to say the
# fundamental roots of `L` together with the characteristic vectors of norm
# different from 1 and 2 lying in the closed fundamental Weyl chamber.
# The roots of length 2 span the root sublattice `R` of `L`,
# and all closest vector problems occurring in `_characteristic_vectors` are
# closest vector problems in `R` for vectors of `R^vee`. Their solutions are
# the minuscule vectors of `R` up to the action of the Weyl group of `R`, and
# these are all we need here: the Weyl group is contained in the orthogonal
# group of `L`, so keeping only the solutions in the closed fundamental
# chamber loses no information. Note that all the vectors we produce have norm
# bigger than 2: they are non-zero and none of them is a root, since a root
# lies in `R` and has trivial class in `R^vee/R`.
# `L` must be positive definite and not represent 1
_reduced_characteristic_vectors_without_1(L::ZZLat) =
  _reduced_characteristic_vectors_and_root_types(L)[1]

# The same, together with the types of the irreducible components of the
# root sublattice `R` and the matrix of its fundamental roots. The roots are
# those of norm 2 and, with `long_roots`, those of greater norm found by
# `_long_fundamental_roots`, provided that `_characteristic_vectors` succeeds
# for the complement with the bound 1000. The last value are the further
# forms which the lattice determines: a multiple of the form
# `(x, y) -> b(p(x), p(y))` for the projection `p` to the orthogonal
# complement of `R`, if neither `R` nor that complement is zero. For `sv2`
# see `_root_lattice_recognition_fundamental`.
function _reduced_characteristic_vectors_and_root_types(L::ZZLat;
                                                        sv2 = nothing,
                                                        long_roots::Bool = false)
  gram = _integral_split_gram(L)[1]
  if long_roots
    # The long roots are optional: they are not used if they leave too many
    # vectors, or vectors whose norms are too large for machine integers
    # although those found without them need not be. Both only depend on `L`.
    res = _reduced_characteristic_vectors_and_root_types(L, sv2, true)
    if res !== nothing
      set = _try_convert_cv_set_to_int(res[1], gram)
      set === nothing || return set, res[2], res[3], res[4]
    end
  end
  set, types, roots, forms =
    _reduced_characteristic_vectors_and_root_types(L, sv2, false)
  return _convert_cv_set_to_int(set, gram), types, roots, forms
end

# The same before the conversion to machine integers, with or without the
# long roots; with them `nothing` is returned if they leave too many vectors.
function _reduced_characteristic_vectors_and_root_types(L::ZZLat, sv2,
                                                        long_roots::Bool)
  n = rank(L)
  gram, d = _integral_split_gram(L)
  @assert isone(d)
  # we use hardcoded cartan matrices etc. which assume L definite
  @assert gram[1,1]>1 "not positive definite"
  # the fundamental roots of `L`, in the coordinates of `L` and grouped into
  # the irreducible components of the root sublattice
  types, components = _root_lattice_recognition_fundamental(L; sv2)
  cap = typemax(Int)
  if long_roots
    # roots of norm greater than 2 are treated like those of norm 2
    fundamental = ZZMatrix[c[i:i, :] for c in components for i in 1:nrows(c)]
    long = _long_fundamental_roots(gram, fundamental)
    if !isempty(long)
      types, components = _root_lattice_recognition_fundamental(
                            L, append!(fundamental, long))
      # Usually this leaves far fewer vectors, but the projection to the
      # complement of the long roots can also have many more characteristic
      # vectors than `L`, and the long roots can have a large index in their
      # primitive closure. So the long roots are only used if that index is
      # at most `cap` and `_characteristic_vectors` succeeds for the
      # projection with the bound `cap`; both only depend on `L`.
      cap = 1000
    end
  end
  if is_empty(components)
    # `L` has no roots, so there is nothing to reduce: the closed
    # fundamental chamber is all of the ambient space.
    # `_characteristic_vectors` returns the characteristic vectors only up to
    # sign; we need all of them for the result to be canonical
    cv = _characteristic_vectors(L)
    append!(cv, ZZMatrix[-v for v in cv])
    return cv, types, zero_matrix(ZZ, 0, n), ZZMatrix[]
  end
  roots = reduce(vcat, components)
  nr = nrows(roots)
  ranges = UnitRange{Int}[]
  k = 0
  for c in components
    push!(ranges, (k+1):(k+nrows(c)))
    k += nrows(c)
  end
  D = _minuscule_tables_of(types, ranges)
  dweights, dd = _dual_weights(D, roots)
  # `v*gram_roots` are the weight coordinates of the vector `v` of `L`
  gram_roots = gram*transpose(roots)
  # The roots of norm `m > 2` of a component form a root system of type ADE
  # rescaled by `m/2`. Their columns are divided by `m/2`, which is exact for
  # these roots; then the weight coordinates are those with respect to the
  # system of type ADE, and only the norms of its minuscule vectors have to
  # be rescaled.
  for (i, (r, t)) in enumerate(D)
    j = first(r)
    m = (roots[j:j, :]*gram_roots[:, j:j])[1, 1]
    m == 2 && continue
    gram_roots[:, r] = divexact(2*gram_roots[:, r], m)
    scaled = Dict(c => (w, s*QQ(m, 2)) for (c, (w, s)) in t.data)
    D[i] = (r, _MinusculeTable(t.d, t.adj, scaled))
  end
  res = ZZMatrix[roots[i:i, :] for i in 1:nr]

  # a basis `BP` of the primitive closure `P` of `R` and vectors `C`
  # completing it to a basis of `L`
  BP, C, index = _adapted_basis(roots)
  # every non-trivial coset of `P/R` contributes a characteristic vector, so
  # with long roots their number is bounded by `cap` as well
  long_roots && index > cap && return nothing
  # the vectors of minimal norm of the non-trivial cosets of `P/R` are
  # characteristic vectors
  cosets = ZZMatrix[zero_matrix(ZZ, 1, n)]
  if !isone(index)
    for a in abelian_group(solve(BP, roots; side=:left))
      is_zero(a) && continue
      push!(cosets, a.coeff*BP)
    end
  end
  # `dd` times the projection to the orthogonal complement of `R` is
  # `dd - G*roots^t*dd*cartan^-1*roots`, and `dd*cartan^-1*roots` is
  # `dweights`, so there is nothing to invert.
  pr = dd*identity_matrix(ZZ, n) - gram_roots*dweights
  dweights_rows = ZZMatrix[dweights[i:i, :] for i in 1:nr]
  # the weight coordinates of the cosets and their projections
  cosets_g = ZZMatrix[v*gram_roots for v in cosets]
  cosets_pr = ZZMatrix[v*pr for v in cosets]
  for i in 2:length(cosets)
    gd = _minuscule_vector(D, cosets_g[i])[1]
    w = deepcopy(cosets_pr[i])
    push!(res, _minuscule_translate!(w, gd, dweights_rows, dd))
  end
  nr == n && return res, types, roots, ZZMatrix[]

  # the remaining characteristic vectors are the lifts of minimal norm of the
  # characteristic vectors of the projection `L2` of `L` to the orthogonal
  # complement of `R`. The vectors `C` project to a basis of `L2`. The
  # projection is self-adjoint, so the Gram matrix of this basis is
  # `C*pr*G*C^t/dd`; the characteristic vectors do not depend on the scale.
  prG = pr*gram
  G2 = C*prG*transpose(C)
  # the basis can be badly conditioned
  G2, T = lll_gram_with_transform(divexact(G2, content(G2)))
  cv2 = _characteristic_vectors(G2, cap)
  cv2 === nothing && return nothing
  # vectors of `L` projecting to the elements of `cv2`
  lifts = reduce(vcat, cv2)*(T*C)
  # `_characteristic_vectors` returns the characteristic vectors only up to
  # sign; we need all of them for the result to be canonical
  lifts = vcat(lifts, -lifts)
  # their weight coordinates and projections
  lifts_g = lifts*gram_roots
  lifts_pr = lifts*pr
  gs = ZZMatrix[zero_matrix(ZZ, 1, nr) for _ in cosets]
  gds = Vector{Vector{Int}}(undef, length(cosets))
  ns = Vector{QQFieldElem}(undef, length(cosets))  #squared norms
  for k in 1:nrows(lifts)
    # the lifts of a characteristic vector of `L2` are the vectors of
    # `vL + P` for the `k`-th row `vL` of `lifts`; their norm is its norm
    # plus the norm of the part in `P`, so it is minimal
    # exactly for the cosets of `P/R` with the shortest minuscule vectors
    # brute force this here
    vg = view(lifts_g, k:k, :)
    vpr = view(lifts_pr, k:k, :)
    for i in 1:length(cosets)
      # the weight coordinates of `vL + cosets[i]`
      gs[i] = add!(gs[i], vg, cosets_g[i])
      gds[i], ns[i] = _minuscule_vector(D, gs[i])
    end
    best = minimum(ns)
    for i in 1:length(cosets)
      ns[i] == best || continue
      w = vpr + cosets_pr[i]
      push!(res, _minuscule_translate!(w, gds[i], dweights_rows, dd))
    end
  end
  return res, types, roots, ZZMatrix[prG]
end

# Return the fundamental roots of `L` together with the characteristic vectors
# of norm different from 1 and 2 lying in the closed fundamental Weyl chamber.
# Note which closed fundamental Weyl chamber is chosen depends internally
# on the choice of an lll reduced basis.
function _reduced_characteristic_vectors(L::ZZLat)
  if gram_matrix(L)[1,1] < 0
    L = rescale(L,-1)
  end
  if !iseven(L)     # splitt off ones if there are any
    ones = ZZMatrix[matrix(ZZ, 1, rank(L), v) for (v, _) in short_vectors(L, 1, 1, Int; check=false)]
    if !is_empty(ones)
      # the vectors of norm one are pairwise orthogonal and split off `L`, so the
      # remaining characteristic vectors are those of the orthogonal complement
      # `M` of the lattice they span; of the vectors of norm one themselves we
      # keep one of each pair
      N = lattice_in_same_ambient_space(L, change_base_ring(QQ, reduce(vcat, ones))*basis_matrix(L))
      M = lll(orthogonal_submodule(L, N)) # lll to improve basis quality
      if !is_zero(rank(M))
        B = change_base_ring(ZZ, solve(basis_matrix(L), basis_matrix(M); side=:left))
        append!(ones, ZZMatrix[matrix(ZZ, v)*B for v in _reduced_characteristic_vectors(M)])
      end
      return _convert_cv_set_to_int(ones, _integral_split_gram(L)[1])
    end
  end
  return _reduced_characteristic_vectors_without_1(L)
end

################################################################################
#
#  Canonical Gram matrix
#
################################################################################

# The reduced characteristic vectors of `L`, which must be positive definite
# and must not represent 1, as a labelled set for the partition backtrack.
# They are not closed under negation: a vector is listed up to sign, with the
# label 1 if only it belongs to the set, -1 if only its negative does, and 0
# if both do. The types, roots and forms are those of
# `_reduced_characteristic_vectors_and_root_types`.
function _labelled_reduced_characteristic_vectors(L::ZZLat; sv2 = nothing)
  labels = Dict{Vector{Int}, Int}()
  set, types, roots, forms = _reduced_characteristic_vectors_and_root_types(
                                L; sv2, long_roots = true)
  for m in set
    v = vec(m)
    s = v[findfirst(!is_zero, v)] < 0 ? -1 : 1
    v = s * v
    labels[v] = get(labels, v, s) == s ? s : 0
  end
  vectors = collect(keys(labels))
  return [(v, 0) for v in vectors], Int[labels[v] for v in vectors], types, roots, forms
end

@doc raw"""
    _canonical_gram_matrix(L::ZZLat)
      -> QQMatrix, ZZMatrix, Vector{ZZMatrix}, ZZRingElem

Given a definite lattice `L` with Gram matrix `G`, return a matrix `C` and a
unimodular matrix `T` with `T*G*transpose(T) == C`, such that `C` only depends
on the isometry class of `L`: two definite lattices are isometric if and only
if their matrices `C` are equal. Generators of the group of all `g` with
`g*G*transpose(g) == G` and its order are returned as well; with
`compute_group = false` they are not computed and `nothing` is returned for
them, which is faster. With `projections = true` the search is guided in
addition by the projection to the orthogonal complement of the roots; this
changes `C`, which is canonical for either choice.

Write `G = s*G1` with `G1` integral, primitive and positive definite. Then
`C = s*C1`. If `G1` has vectors of norm 1, they span an orthogonal summand
`ZZ^k`, and `C1` is the identity matrix of size `k` next to the canonical
Gram matrix of the complement. Otherwise `C1` is the canonical form of `G1`
together with its reduced characteristic vectors [BH, Section 7], which are
determined by the lattice up to its Weyl group; see
`LatticePartitionBacktrack.canonical_form`. The Weyl group is the one
generated by the reflections in the roots of norm 2 and in those of greater
norm found by `_long_fundamental_roots`.

!!! note
    The matrix `C` may change between different versions of Hecke.
"""
function _canonical_gram_matrix(L::ZZLat; compute_group::Bool = true,
                               projections::Bool = false)
  @req is_definite(L) "Lattice must be definite"
  G = gram_matrix(L)
  n = rank(L)
  none = (nothing, nothing)
  if n <= 1
    T = identity_matrix(ZZ, n)
    compute_group || return G, T, none...
    # in rank one, G1 = (1) and the group is generated by -1
    return G, T, ZZMatrix[-T], ZZ(n + 1)
  end
  # G == GZ / d, so the scale of `L` is the content of GZ divided by d
  GZ, d = _integral_split_gram(L)
  c = sign(GZ[1, 1]) * content(GZ)
  s = c // d
  G1, T1 = divexact(GZ, c), identity_matrix(ZZ, n)
  # Reduction makes the enumerations cheap. It costs as much for a reduced
  # matrix as for any other, so it is skipped if `L` is known to be reduced.
  if !get_attribute(L, :is_lll_reduced, false)
    G1, T1 = lll_gram_with_transform(G1)
  end
  M = integer_lattice(; gram = G1, cached = false, check = false)
  set_attribute!(M, :is_definite, true)
  set_attribute!(M, :is_lll_reduced, true)
  # The vectors of norm at most 2 are enumerated once: those of norm 1 are
  # needed here, and all of them for the roots.
  sv2 = LatticePartitionBacktrack.fits_int(G1) ?
          __short_vectors(G1, nothing, 2) : nothing
  # the vectors of norm 1; there are none if M is even, that is, if the
  # diagonal entries of its Gram matrix are even
  sv = !any(isodd, diagonal(G1)) ? Tuple{Vector{Int}, Int}[] :
       sv2 !== nothing ? filter(x -> isone(x[2]), sv2) :
       short_vectors(M, 0, 1)
  if !isempty(sv)
    # The vectors of norm 1 span a sublattice S = ZZ^k, and M is the
    # orthogonal sum of S and its complement K. Both are determined by M, so
    # the identity matrix next to the canonical Gram matrix of K is
    # canonical, and O(M) is the product of O(S) and O(K).
    S, K, gensS, orderS = _norm_one_sublattice_automorphism_group(
                            M, sv; doauto = compute_group)
    k = rank(S)
    CK, TK, gensK, orderK = _canonical_gram_matrix(K; compute_group,
                                                   projections)
    BS = change_base_ring(ZZ, basis_matrix(S))
    BK = change_base_ring(ZZ, basis_matrix(K))
    C1 = diagonal_matrix(identity_matrix(QQ, k), CK)
    T = vcat(BS, TK * BK)
    compute_group || return s * C1, T * T1, none...
    B = vcat(BS, BK)
    Binv = inv(B)
    gens = ZZMatrix[Binv * diagonal_matrix(g, identity_matrix(ZZ, n - k)) * B
                    for g in gensS]
    append!(gens, (Binv * diagonal_matrix(identity_matrix(ZZ, k), g) * B
                   for g in gensK))
    order = orderS * orderK
  else
    vectors, labels, types, roots, forms =
      _labelled_reduced_characteristic_vectors(M; sv2)
    # The further forms are determined by the lattice, so the group and
    # the result being canonical do not depend on them; they only guide the
    # search.
    projections || empty!(forms)
    canonical, T, gens, order = LatticePartitionBacktrack.canonical_form(
                                  pushfirst!(forms, G1), vectors, labels;
                                  compute_group)
    C1 = change_base_ring(QQ, canonical[1])
    compute_group || return s * C1, T * T1, none...
    # The set consists of the fundamental roots of a Weyl chamber and of
    # vectors determined by them, none of which is a root. The Weyl group W
    # is normal in O(M) and acts simply transitively on the chambers, so
    # O(M) is the semidirect product of W and the stabilizer of the set.
    append!(gens, (_reflection(G1, roots[i:i, :]) for i in 1:nrows(roots)))
    order *= _weyl_group_order(types)
  end
  T1inv = inv(T1)
  return s * C1, T * T1, ZZMatrix[T1inv * g * T1 for g in gens], order
end
