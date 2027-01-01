########################################################################################
#
#            Short vectors with condition
#
########################################################################################

raw"""
    short_vectors_with_condition(L::ZZLat; search_fixed_vectors::Bool, search_invariant_subspace::Bool, use_dual::Bool)

Return a list of vectors, that contains the orbits of the standard basis vectors
under the reduced automorphism group $\mathrm{Aut}(L, \rho)$
together with a list of $\mathrm{Aut}(L, \rho)$-invariant gram matrices
where $\rho$ is a Weyl vector of the root sublattice of `L`.
Also return a list of invariants and the invariants of the standard basis vectors.

# Input
- `search_fixed_vectors::Bool` -- take sums of vectors with the same invariants
  to obtain new invariant vectors. Use it to refine the invariant. Rinse and repeat.
- `search_invariant_subspace::Bool` -- compute the span of the vectors with the same invariants

# Output:
- a tuple `(V, G, (invariants,target_invariants))` consiting of:
- a list of tuples `V = [(v_1, n_1), (v_2, n_2), ....]`;
  where `v_i` is a point of `L` and `n_i=[n_i1,...,n_ik]` a list of integers
- a list of symmetric integer matrices `G = [G_1, ..., G_k]`;
such that:
- `dot(v_i,G[j]*v_i) == n_ij` for all `i` and for all `j` in `1,...,k`.
- the standard basis vectors and their norms with respect to `G` are contained in `V`
- `invariants` is a list of vectors of the form `[weyl_vector_contribution, v1_contribution, fixed_vector_contribution]`
  where `weyl_vector_contribution` is the contribution to the invariant coming from the weyl vector,
  `v1_contribution` is the contribution coming from the fixed part and `fixed_vector_contribution` is the contribution coming from the fixed vectors.
"""
function short_vectors_with_condition(L::ZZLat;
                                      search_fixed_vectors::Bool=false,
                                      search_invariant_subspace::Bool=false,
                                      use_dual::Bool=false, sort::Symbol=:rank)
  return short_vectors_with_condition(ZZRingElem, L; search_fixed_vectors, search_invariant_subspace, use_dual, sort)
end

function short_vectors_with_condition(T::Type,
                                      L::ZZLat;
                                      search_fixed_vectors::Bool=true,
                                      search_invariant_subspace::Bool=false,
                                      use_dual::Bool=false, sort::Symbol=:rank)
  _data = _short_vectors_with_condition_preprocessing(L; use_dual, sort)
  return _short_vectors_with_condition(T, _data...; search_fixed_vectors, search_invariant_subspace)
end


function short_vectors_with_condition(::Type{T}, L1::ZZLat,
                                      L2::ZZLat) where T
  _notisom = (Tuple{Vector{T},Vector{T}}[],ZZMatrix[],(Int[],Int[]))
  notisom = (false, _notisom, _notisom)
  # We disable the search for fixed vectors and invariant subspaces
  # because it would be difficult to match them
  search_fixed_vectors = false
  search_invariant_subspace = false
  pre1, (root_type1, fundamental_roots1), invariant_matrix1 = _short_vectors_with_condition_preprocessing_with_root_data(L1)
  pre2, (root_type2, fundamental_roots2), invariant_matrix2 = _short_vectors_with_condition_preprocessing_with_root_data(L2)
  _V1 = Vector{Tuple{Vector{T},Vector{T}}}()
  _V2 = Vector{Tuple{Vector{T},Vector{T}}}()
  if root_type1 != root_type2 || rank(L1) != rank(L2) || det(L1) != det(L2)
    return notisom
  end
  n = rank(L1)

  L1,successive_sublattices1, B1, Binv1, projection_ranges1, projL1, projL_gram1, denoms1, target_fixed_part1, target_norms1,grams1 = pre1
  L2,successive_sublattices2, B2, Binv2, projection_ranges2, projL2, projL_gram2, denoms2, target_fixed_part2, target_norms2,grams2 = pre2

  R1 = basis_matrix(successive_sublattices1[1])
  R2 = basis_matrix(successive_sublattices2[1])
  proj1 = solve(R1, projL1[1];side=:left)
  proj2 = solve(R2, projL2[1];side=:left)
  if proj1 != proj2 || denoms1!=denoms2 || length(projL1) != length(projL2)
    return notisom
  end
  target_fixed_part1_wrt_R2 = Tuple{Vector{ZZRingElem},ZZRingElem}[]
  r = nrows(R2)
  for (v,d) in target_fixed_part1
    # TODO: Inefficient ... just do one matrix multiplication instead
    v = matrix(QQ, 1, r, v)
    v1 = v*B1[1:r,:]
    w = ZZ.((solve(R1,v1;side=:left)*R2)*Binv2)
    push!(target_fixed_part1_wrt_R2, (w[1,1:r],d))
  end
  out1 = _short_vectors_with_condition(T,pre1...; search_fixed_vectors, search_invariant_subspace, mode=:auto)
  out2 = _short_vectors_with_condition(T,   L2,successive_sublattices2, B2, Binv2, projection_ranges2, projL2, projL_gram2, denoms2, target_fixed_part1_wrt_R2, target_norms1,grams2 ; search_fixed_vectors, search_invariant_subspace, mode=:iso)
  # can we do without?
  if length(_V1)!=length(_V2) || length(grams1)!=length(grams2)
    return notisom
  end
  return true, out1, out2
end

########################################################################################
#
#            Preprocessing
#
########################################################################################

function _short_vectors_with_condition_preprocessing(L::ZZLat; use_dual::Bool=false, sort=:rank)
  root_types, fundamental_roots = _root_lattice_recognition_fundamental(L)
  fixed_space, isotypic_coinvariant_space, weyl_vector = _weyl_group(L, root_types, fundamental_roots)
  return _short_vectors_with_condition_preprocessing(L, fundamental_roots, weyl_vector, fixed_space, isotypic_coinvariant_space, sort, use_dual)
end

function _short_vectors_with_condition_preprocessing_with_root_data(L::ZZLat; use_dual::Bool=false)
  root_types, fundamental_roots = _root_lattice_recognition_fundamental(L)
  fixed_space, isotypic_coinvariant_space, weyl_vector = _weyl_group(L, root_types, fundamental_roots)
  return _short_vectors_with_condition_preprocessing(L, fundamental_roots, weyl_vector, fixed_space, isotypic_coinvariant_space, :rank, use_dual), (root_types, fundamental_roots), fixed_space
end

function _short_vectors_with_condition_preprocessing(L::ZZLat,
                                                     fundamental_roots::Vector{ZZMatrix},
                                                     weyl_vector::Vector{QQFieldElem},
                                                     fixed_space,
                                                     isotypic_coinvariant_space,
                                                     sort::Symbol=:rank,
                                                     use_dual::Bool=false,
                                                     )
  @assert rank(L)==degree(L)
  @hassert :ShortVec 1 isone(basis_matrix(L))
  n = rank(L)
  V = ambient_space(L)
  R_fix = lattice(V, fixed_space; is_basis=true, check=false)
  R_cofix = [lattice(V, b; is_basis=true, check=false) for b in isotypic_coinvariant_space]
  R = reduce(vcat, fundamental_roots; init=zero_matrix(ZZ, 0, rank(L)))
  GZZ,_  = _integral_split_gram(L)
  Rperp = ZZLat[lattice(V, b; is_basis=true, check=false) for b in _successive_sublattices(GZZ, kernel(GZZ*transpose(R); side=:left))]
  successive_sublattices = append!([R_fix], R_cofix, Rperp)
  @vprintln :ShortVec 1 "largest successive sublattice of rank $(maximum(rank.(successive_sublattices)[2:end]))"
  m = length(successive_sublattices)
  if sort == :rank
    # don't touch the first one because it consists of the fixed part, i.e. the seeds
    view_successive = view(successive_sublattices,2:m)
    p = sortperm(view_successive; by=rank)
    p = append!([1], 1 .+ p)
    pinv = invperm(p)
    sort!(view_successive;by=rank)
    no_split = pinv[1:1+length(R_cofix)]
  elseif sort == :root
    # don't touch the first one because it consists of the fixed part, i.e. the seeds
    # do the root part first
    k = 1 + length(R_cofix)
    sort!(view(successive_sublattices,k:m);by=rank);
    no_split = collect(1:k)
  end
  # Compute L_1,  ... , L_n
  projL, projL_gram, projection_ranges, denoms, successive_sublattices, Binv, grams = _grams_proj(L, successive_sublattices; split_further=use_dual, no_split)

  m = length(successive_sublattices)
  B = reduce(vcat, projL)
  @hassert :ShortVec 1 isone(B*Binv)

  target_norms = Vector{ZZRingElem}[zeros_array(ZZ, m) for i in 1:n]
  for k in 1:m
    for i in 1:n
      target_norms[i][k] = grams[k][i,i]
    end
  end
  rhoG = _numerator(weyl_vector)*GZZ
  r1 = projection_ranges[1]
  target_fixed_part = [(Binv[i, r1], rhoG[i]) for i in 1:n]

  return L, successive_sublattices, B, Binv, projection_ranges, projL, projL_gram, denoms, target_fixed_part, target_norms, grams
end


# Let `L_i` be the projection of `L` to the space spanned by the i-th of the
# given sublattices, which are pairwise orthogonal and span the space. Return
#
# - `projL[i]`, a basis of `L_i`, which is reduced for i > 1,
# - `projL_gram[i]`, the Gram matrix of this basis times `denoms[i]`,
# - the ranges of the `L_i` in the basis of their sum which these form,
# - `denoms`,
# - the sublattices, split further if this is asked for,
# - `Binv`, whose rows are the standard basis vectors in this basis, and
# - `grams[i]`, the matrix of the form `denoms[i] b(p_i x, p_i y)` on `L`,
#   where `p_i` is the projection to `L_i`.
#
# The projection to an orthogonal summand is self-adjoint and it is the
# adjoint of the inclusion: for a basis `F` of the summand and the Gram
# matrix `G` of `L` the vector `x` projects to the vector with the
# coordinates `x G F^t (F G F^t)^-1`. So only Gram matrices of the summands
# are inverted, and `b(p_i x, p_i y) = b(p_i x, y)` saves a product.
function _grams_proj(L::ZZLat, successive_sublattices::Vector{ZZLat}; split_further::Bool=false, no_split=Int[])
  m = length(successive_sublattices)
  rkLL = rank.(successive_sublattices)
  gramLZZ, _ = _integral_split_gram(L)
  n = nrows(gramLZZ)
  if split_further
    V = ambient_space(L)
    successive_sublattices1 = ZZLat[]
    sizehint!(successive_sublattices1, m)
  end
  r1 = 1
  r2 = rkLL[1]
  projL = Vector{QQMatrix}(undef, m) # projL[i] = L_i := image(L->(L_1+...+L_i)\otimes QQ)
  projL_gram = Vector{ZZMatrix}(undef, m) # lll reduced
  projection_ranges = Vector{UnitRange{Int64}}(undef, m)
  denoms = Vector{ZZRingElem}(undef, m)
  Binv = zero_matrix(ZZ, n, n)
  grams = Vector{ZZMatrix}(undef, m)
  splitted_further=false
  for i in 1:m
    projection_ranges[i] = r1:r2
    FZ, _ = integral_split(basis_matrix(successive_sublattices[i]), ZZ)
    # `X/den` are the coordinates of the projections of the standard basis
    # vectors with respect to `FZ`
    if rkLL[i] == n
      # the projection is the identity
      X, den = pseudo_inv(FZ)
    else
      Y = gramLZZ*transpose(FZ)
      N, den = pseudo_inv(FZ*Y)
      X = Y*N
    end
    SZ = hnf(X)[1:rkLL[i], :]*FZ
    di = abs(den)
    g = gcd(content(SZ), di)
    SZ = divexact(SZ, g)
    di = divexact(di, g)
    denoms[i] = di
    YS = SZ*gramLZZ
    Gi = divexact!(YS*transpose(SZ), di)
    if i > 1
      Gi, U = lll_gram_with_transform(Gi) # inplace variant caused segfault problems
      SZ = mul!(SZ, U, SZ)
      YS = mul!(YS, U, YS)
    end
    Si = change_base_ring(QQ, SZ)
    Si = mul!(Si, QQ(1, di))
    if split_further
      # this part is not optimized, turned off by default
      if rkLL[i] > 1 && !(i in no_split)
        Li = lattice(V, Si; is_basis=true, check=false)
        set_attribute!(Li,:_integral_split_gram=>(Gi, ZZ(1)))
        set_attribute!(Li,:is_lll_reduced=>true)
        Li_split = _successive_sublattices(Li; use_dual=false)
        splitted_further = splitted_further || length(Li_split)>1
        append!(successive_sublattices1, Li_split)
      else
        push!(successive_sublattices1, successive_sublattices[i])
      end
    end
    projL[i] = Si
    projL_gram[i] = Gi
    # the coordinates of the projections of the standard basis vectors with
    # respect to `Si`
    if rkLL[i] == n
      N, den = pseudo_inv(SZ)
      C = divexact(di*N, den)
    else
      N, den = pseudo_inv(Gi)
      C = divexact(transpose(YS)*N, den)
    end
    Binv[:, r1:r2] = C
    grams[i] = C*YS
    r1 += rkLL[i]
    if i < m
      r2 += rkLL[i+1]
    end
  end
  if splitted_further
    sort!(view(successive_sublattices1, 2:length(successive_sublattices1)); by=rank)
    return _grams_proj(L, successive_sublattices1;split_further=false)
  end
  return projL, projL_gram, projection_ranges, denoms, successive_sublattices, Binv, grams
end

function _short_vectors_with_condition(::Type{CoeffType},
                                                L::ZZLat,
                                                successive_sublattices::Vector{ZZLat},
                                                B::QQMatrix,
                                                Binv::ZZMatrix,
                                                projection_ranges::Vector{UnitRange{Int}},
                                                projL::Vector{QQMatrix},
                                                projL_gram::Vector{ZZMatrix},
                                                denoms::Vector{ZZRingElem},
                                                target_fixed_part::Vector{Tuple{Vector{ZZRingElem}, ZZRingElem}},
                                                target_norms::Vector{Vector{ZZRingElem}},
                                                grams::Vector{ZZMatrix};
                                                search_fixed_vectors::Bool=true,
                                                search_invariant_subspace::Bool=false,
                                                mode::Symbol=:auto,
                                                targets::AbstractVector{Int}=1:rank(L),
                                                max_enum::Int=typemax(Int)) where {CoeffType <: Union{Int, ZZRingElem}}
  # The vectors which look like one of the basis vectors with index in
  # `targets` are returned, or `nothing` as soon as there are more than
  # `max_enum` of them at one of the stages below.
  #
  # Let L_i := proj[i](L)
  # We lll reduce each L_i and work throughout with the basis
  # M = L_1 + L_2 + ... + L_n
  # Set flag_proj[i] = sum(proj[1:i]) : L --> L_1 + ... + L_i=:N_i and let M_i < N_i be the image
  # We build up the short vectors along the flag
  # M_1 < M_2 < M_3 < .... < M_n = L
  # The step M_i to M_{i+1} is via
  # M_{i+1} < M_i + L_{i+1}
  # and testing for integrality
  # In the postprocessing we transform from the basis of M to the basis of L.
  if CoeffType === ZZRingElem
    VectorType = Vector{ZZRingElem}
  else
    VectorType = LinearAlgebra.Adjoint{Int64, Vector{Int64}}
  end
  rkL = rank(L)
  gramZZ, _ = _integral_split_gram(L)
  V = ambient_space(L)
  rkLL = rank.(successive_sublattices)
  # heuristic to turn off the search
  if maximum(rkLL[2:end]; init=0)<8
    #search_invariant_subspace = false
  end
  tmpZZ = ZZ()

  L_in_L1toLn = hnf(Binv)
  successive_grams = [_int_matrix_with_overflow(j, tmpZZ) for j in projL_gram]
  toprojL1 = view(Binv,:,1:nrows(projL[1])) # L --> projL1

  # Keys: ([v1^2, v2^2,...,vi^2],[invariant_subspace_norms], v*G*weyl_vector^T, v1, [fixed_vector_stuff])
  # Key => list of vectors with these invariants
  # the coordinates of v1 are assured to be canonical(!), therefore this works also for isomorphism testing
  KeyType = Tuple{Vector{CoeffType}, Vector{CoeffType}, CoeffType, Vector{CoeffType}, Vector{CoeffType}}
  # Piece together the invariants of the targets
  normalized_targets = Vector{CoeffType}[]  # needed for _vector_sums
  _tmp = ZZ()
  target_invariants = Vector{KeyType}()
  n1 = rkLL[1]
  signs = Int[]
  for i in targets
    norms = target_norms[i]
    _v1, _v1_weyl = target_fixed_part[i]
    v1 = CoeffType.(_v1)
    v1_weyl = CoeffType(_v1_weyl)
    # transform from the basis of L to that of L_1
    if v1_weyl < 0
      v1 = -v1
      v1_weyl = -v1_weyl
      _sign = -1
    elseif v1_weyl > 0
      _sign = 1
    elseif v1_weyl == 0
      v1, _sign = _canonicalize_with_data!(v1)
    end
    push!(signs, _sign)
    _key = (norms, CoeffType[], v1_weyl, v1, CoeffType[])
    push!(target_invariants, _key)
    if mode==:auto
      # entry by entry, since a row of `Binv` allocates all its entries; the
      # product is a new element also if `CoeffType` is `ZZRingElem`
      push!(normalized_targets,
            CoeffType[_sign * CoeffType(getindex!(_tmp, Binv, i, j)) for j in 1:ncols(Binv)])
    end
  end

  # Initialisation for the first projection (i = 1)
  short_vectors1 = Dict{KeyType, Vector{VectorType}}()
  for _b in target_invariants
    # We take only one representative up to sign, even if both show up in the targets
    (n,i,t,v1,f) = _b
    b = (n[1:1],i,t,v1,f)
    v1t = __not_adj(v1)
    existing = get(short_vectors1, b, nothing)
    if !isnothing(existing)
      # different targets can have the same first projection
      if !(v1t in existing)
        push!(existing, v1t)
      end
    else
      short_vectors1[b]=[v1t]
    end
  end
  @vprintln :ShortVec 1 "Ranks of successive sublattices $(rank.(successive_sublattices))"
  zeroCoeff = zero(CoeffType)
  for i in 2:length(projL)
    @vprintln :ShortVec 1 "Round i=$i"
    @hassert :ShortVec 1 all(allunique, values(short_vectors1))
    @hassert :ShortVec 1 allunique(reduce(vcat, values(short_vectors1)))
    short_vectors2 = Dict{KeyType,Vector{VectorType}}()
    for a in Set((n[1][1:i], n[2:end]...) for n in target_invariants)
      short_vectors2[a] = VectorType[]
    end

    # prepare for integrality test
    #N_i = reduce(vcat, projL[j] for j in 1:i)
    ni = sum(nrows(projL[j]) for j in 1:i)
    Sf, _, Vf = __snf_with_transform(view(L_in_L1toLn,1:ni,1:ni), false, true, is_hnf=true)
    _eldivNi_mod_Mi = diagonal(Sf)
    n_ones = count(isone, _eldivNi_mod_Mi)
    for i in n_ones+1:ncols(Vf), j in 1:nrows(Vf)
      # in place: a column of `Vf` allocates all its entries
      Vf[j, i] = mod!(_tmp, getindex!(_tmp, Vf, j, i), _eldivNi_mod_Mi[i])
    end
    eldivNi_mod_Mi = __not_adj(CoeffType.(_eldivNi_mod_Mi[n_ones+1:end]))
    r1 = sum(nrows(projL[j]) for j in 1:i-1)
    if CoeffType == Int
      _nc = ncols(Vf)
      _nr = nrows(Vf)
      VfN_iminus1 = _int_matrix_with_overflow(view(Vf, 1:r1, n_ones+1:_nc), tmpZZ)
      VfLi = _int_matrix_with_overflow(view(Vf, r1+1:_nr, n_ones+1:_nc), tmpZZ)
    else
      VfN_iminus1 = @view Vf[1:r1, n_ones+1:end]
      VfLi = @view Vf[r1+1:end, n_ones+1:end]
    end
    @assert nrows(VfLi) == nrows(projL[i])
    @vprintln :ShortVec 3 "elementary divisors $eldivNi_mod_Mi at stage i=$i"

    # prepare for filtering by norm
    target_norm_i = Set(n[1][i] for n in target_invariants)
    target_norm = Dict{CoeffType, Set{KeyType}}()
    for n in target_invariants
      # keep only the invariants valid at stage i
      a = n[1][i]
      b = (n[1][1:i-1], n[2:end]...)
      push!(get!(() -> Set{KeyType}(), target_norm, a), b)
    end

    # prepare gluing data
    rank_i = nrows(projL[i])
    tmp_u = __zeros_array(CoeffType, ncols(VfN_iminus1))
    short_vectors1_by_glue = Dict{Vector{CoeffType},Dict{KeyType, Vector{VectorType}}}()
    zero_target_norm = get(target_norm, zeroCoeff, nothing)
    for k1 in keys(short_vectors1)
      for a in short_vectors1[k1]
        a_mod_Mi =__mul_mod!(tmp_u, a, VfN_iminus1, eldivNi_mod_Mi)
        k = a_mod_Mi
        # take into account that short_vectors returns only non-zero vectors.
        if !isnothing(zero_target_norm) && k1 in zero_target_norm && iszero(k)
          push!(k1[1], zeroCoeff)
          #@assert !(-__vcat(a,__zeros_array(CoeffType, rank_i)) in reduce(vcat,values(short_vectors2))) k1
          push!(short_vectors2[k1], __vcat(a,__zeros_array(CoeffType, rank_i)))
          pop!(k1[1])
        end
        D = get(short_vectors1_by_glue, k, nothing)
        if !isnothing(D)
          vectors_for_key = get(D, k1, nothing)
          if !isnothing(vectors_for_key)
            push!(vectors_for_key, a)
          else
            D[k1] = [a]
          end
        else
          short_vectors1_by_glue[__copy_vector_key(k)] = Dict(k1=>[a])
        end
      end
    end
    # the following gives an epsilon speedup
    #DNeg = Dict{Vector{Int},Vector{Int}}()
    #for k in keys(short_vectors1_by_glue)
    #  u = mod.((-).(k), eldivNi_mod_Mi')
    #  DNeg[u] = k
    #end
    # lower and upper bound for short vector enumeration of L_i
    ma = CoeffType(maximum(target_norm_i))
    mi = CoeffType(minimum(i for i in target_norm_i if !iszero(i);init=ma))
    @vprintln :ShortVec 2 "Short vector round no $i: rank $(nrows(projL[i])) minimum $mi maximum $ma target $(sort(collect(target_norm_i)))"
    tmp_u1 = __zeros_array(CoeffType, ncols(VfLi))
    tmp_u2 = __zeros_array(CoeffType, ncols(VfLi))
    Gi = projL_gram[i] # already lll reduced
    tmp_s = __zeros_array(CoeffType, ncols(Gi))
    @vprintln :ShortVec 5 "gram=$Gi"
    # Only the iterator can be given up, the list is faster. The iterator
    # reuses s; it is copied whenever it is stored.
    vectors = max_enum == typemax(Int) ? __short_vectors(Gi, mi, ma) :
                                         __short_vectors_it(Gi, mi, ma)
    number = _glue_enumerated_vectors!(short_vectors2, vectors, max_enum, target_norm,
                                       short_vectors1_by_glue, VfLi, eldivNi_mod_Mi,
                                       tmp_u1, tmp_u2, tmp_s, CoeffType)
    number > max_enum && return nothing

    if search_fixed_vectors
      vs = _vector_sums(short_vectors2, projection_ranges[1:i], successive_grams) # with overflow
      @vprintln :ShortVec 3 "$(length(vs)) fixed vectors at stage i=$i"
      target_invariants, signs = _update_targets(target_invariants, vs, normalized_targets, signs)
      target_invariants_i = [(k[1][1:i],k[2:end]...) for k in target_invariants]
      short_vectors2 = _update_short_vector_dict(short_vectors2, vs, target_invariants_i)
    end
    short_vectors1 = short_vectors2
    @vprintln :ShortVec 2 "$(sum(length(i) for i in values(short_vectors1);init=0)) vectors at stage i=$i"

    @vprintln :ShortVec 2 "$(length(short_vectors1)) buckets"
  end
  @hassert :ShortVec 1 allunique(reduce(vcat, values(short_vectors1)))
  search_invariant_subspace = search_invariant_subspace && sum(length(v) for v in values(short_vectors1); init=0) > 100 # Todo: heuristic needs tuning
  if search_invariant_subspace
    invariant_gram = _add_invariant_subspace_data!(CoeffType, grams, target_invariants,
                                                   short_vectors1, projection_ranges,
                                                   projL_gram, Binv, targets)
  end

  # After the first stage the vectors are those of the targets themselves;
  # after a later stage each one was assembled for its place in the list.
  fresh = length(projL) > 1
  output, invariants, target_invariants_output = _postprocess_short_vectors_with_condition(CoeffType, B, denoms, gramZZ, grams, signs, target_invariants, short_vectors1, fresh)


  if get_assertion_level(:ShortVec) > 1
    @assert length(unique((output))) == length(output)
    n = rank(L)
    target_norms = [[CoeffType(grams[i][j,j]) for i in 1:length(grams)] for j in 1:n]
      c = 0
    for (v, n) in output
      @assert all(dot(v, grams[i], v) == n[i] for i in 1:length(grams)) "norms do not match with gram matrices"
      if mode==:auto
        #@assert n in target_norms
        if n in target_norms
          c +=1
        end
      end
    end
    # This test makes sense only in automorphism mode
    if mode == :auto
      E = CoeffType.(identity_matrix(ZZ, n))
      for i in targets
        ei = E[i,:]
        @assert any(ei==j[1] ||-ei==j[1] for j in output) "Basis vector e_$i is missing"
        j = findfirst(==(ei), first.(output))
      end
    end
  end
  @vprintln :ShortVec 1 "computed $(length(output)) target vectors"
  @assert length(invariants) == length(output)
  return output, grams, (invariants, target_invariants_output)
end

# `invariants[2][i]` belongs to the basis vector with index `targets[i]`.
function _add_multiset_invariant!(sv, invariants, dual_root_orbits::Vector{Matrix{Int}},
                                  targets::AbstractVector{Int}=1:length(invariants[2]))
  @assert length(sv) == length(invariants[1])
  l = length(sv)
  invs, target_invs = invariants
  uinvs = Vector{UInt}(undef, l)
  target_uinvs = Vector{UInt}(undef, length(target_invs))
  n_orbits = length(dual_root_orbits)
  max_orbit_len = maximum((nrows(R) for R in dual_root_orbits); init=0)
  wbuf = [Vector{Int}(undef, nrows(R)) for R in dual_root_orbits]
  ms = MSet{Int}()
  ms_neg = MSet{Int}()

  for i in 1:l
    @inbounds v = sv[i][1]
    m = 0 #signed hash
    u = UInt(0) # unsigned hash
    @inbounds for j in 1:n_orbits
      w = wbuf[j]
      R = dual_root_orbits[j]
      nr = nrows(R)
      LinearAlgebra.mul!(w, R, v)
      _fill_mset_counts!(ms, w)
      _fill_negated_mset_counts!(ms_neg, ms)
      u = hash(hash(ms) ⊻ hash(ms_neg), u)
      m = _signed_hash(ms, m) # common signed hash
    end
    uinvs[i] = u
    invs[i] = _signed_hash(invs[i], m) # common signed hash
  end
  for i in 1:length(target_invs)
    m = 0
    u = UInt(0)
    @inbounds for j in 1:n_orbits
      R = dual_root_orbits[j]
      w = wbuf[j]
      nr = nrows(R)
      for k in 1:nr
        @inbounds w[k] = R[k, targets[i]]
      end
      _fill_mset_counts!(ms, w)
      _fill_negated_mset_counts!(ms_neg, ms)
      u = hash(hash(ms) ⊻ hash(ms_neg), u)
      m = _signed_hash(ms, m)
    end
    target_uinvs[i] = u
    target_invs[i] = _signed_hash(target_invs[i], m)
  end
  S = Set(target_invs)
  Su = Set(target_uinvs)
  for i in target_invs push!(S, -i) end
  mask = [!(i in S) for i in invs]
  masku = [!(i in Su) for i in uinvs]
  mask = mask .| masku
  deleteat!(invs, mask)
  deleteat!(uinvs, mask)
  deleteat!(sv, mask)
  return sv, invariants, (uinvs, target_uinvs)
end

function _fill_mset_counts!(ms::MSet{T}, w::AbstractVector{T}) where {T}
  d = ms.dict
  empty!(d)
  @inbounds for x in w
    add_to_key!(d, x, 1)
  end
  return ms
end

function _fill_negated_mset_counts!(ms_neg::MSet{T}, ms::MSet{T}) where {T <: Signed}
  d_neg = ms_neg.dict
  empty!(d_neg)
  @inbounds for (x, multiplicity) in ms.dict
    d_neg[-x] = multiplicity
  end
  return ms_neg
end

# The innermost loop of `_short_vectors_with_condition`, as a function of its
# own: `vectors` is a list or an iterator, and with the loop inside that
# function every element and every step of the iteration was boxed. Returns
# the number of vectors found, or more than `max_enum` if it was given up.
function _glue_enumerated_vectors!(short_vectors2, vectors, max_enum::Int, target_norm,
                                   short_vectors1_by_glue, VfLi, eldivNi_mod_Mi,
                                   tmp_u1, tmp_u2, tmp_s,
                                   ::Type{CoeffType}) where {CoeffType}
  number = 0
  # A list hands its vectors over, while an iterator uses the same one again.
  # If the vectors of the earlier stages are empty, a vector s of the list is
  # stored itself the first time it is needed, negated in place if -s is
  # asked for; every further time a copy is made as usual.
  owned = vectors isa Vector && CoeffType === Int
  for (s, q) in vectors
    # This is the innermost loop - do as little as possible here
    number > max_enum && return number
    free = owned
    negated = false
    target_norm_q = get(target_norm, q, nothing)
    isnothing(target_norm_q) && continue
    if CoeffType===ZZRingElem
      tmp_s = set!.(tmp_s, s)
    else
      tmp_s = s'
    end
    s_mod_Mi = __mul_mod!(tmp_u1, tmp_s, VfLi, eldivNi_mod_Mi)
    k1plus = s_mod_Mi
    D = get(short_vectors1_by_glue, k1plus, nothing)
    if !isnothing(D)
      for t in target_norm_q
        Dt = get(D, t, nothing)
        isnothing(Dt) && continue
        push!(t[1], q)
        sv2t = short_vectors2[t]
        for b in Dt
          #@assert !(__vcat(b, -tmp_s) in reduce(vcat,values(short_vectors2)))
          #push!(sv2t, __vcat(b, -tmp_s))
          if free && isempty(b)
            s .= .-s
            negated = true
            free = false
            push!(sv2t, tmp_s)
          elseif negated
            # tmp_s is -s by now
            push!(sv2t, __vcat(b, __copy_before_vcat(tmp_s)))
          else
            push!(sv2t, __vcat_neg(b, tmp_s))
          end
        end
        number += length(Dt)
        pop!(t[1])
      end
    end
    k1minus = __neg_mod!(tmp_u2, s_mod_Mi, eldivNi_mod_Mi)
    #if k1minus in keys(short_vectors1_by_glue)
    #if k1plus in keys(DNeg)
    #  k1minus = DNeg[k1plus]  # the dict variant is 0.2 ms faster ... not worth it
    #elsenormalized_targets
    #  continue
    #end
    D = get(short_vectors1_by_glue, k1minus, nothing)
    if !isnothing(D)
      for t in target_norm_q
        Dt = get(D, t, nothing)
        isnothing(Dt) && continue
        iszero(t[1]) && iszero(t[5]) && continue # avoid overcounting
        push!(t[1], q)
        sv2t = short_vectors2[t]
        for b in Dt
          #@assert !(__vcat(b, tmp_s) in reduce(vcat,values(short_vectors2)))
          if negated
            push!(sv2t, __vcat_neg(b, tmp_s))
          elseif free && isempty(b)
            free = false
            push!(sv2t, tmp_s)
          else
            push!(sv2t, __vcat(b, __copy_before_vcat(tmp_s)))
          end
        end
        number += length(Dt)
        pop!(t[1])
      end
    end
  end
  return number
end

function _postprocess_short_vectors_with_condition(::Type{CoeffType},
                                                   B::QQMatrix,
                                                   denoms::Vector{ZZRingElem},
                                                   gramZZ::ZZMatrix,
                                                   grams::Vector{ZZMatrix},
                                                   signs::Vector{Int},
                                                   target_invariants,
                                                   short_vectors,
                                                   fresh::Bool = false) where {CoeffType}
  A, d = integral_split(B, ZZ)
  if CoeffType === Int && fits(Int, d)
    # Bound the partial sums of z*A and leave room for sign normalization.
    matrix_bits = maximum(nbits, A) + nbits(max(0, nrows(A) - 1))
    bound = typemax(Int) >> matrix_bits
    if bound > 0 &&
       all(z -> all(x -> -bound <= x <= bound, parent(z)),
           Iterators.flatten(values(short_vectors)))
      A = _int_matrix_with_overflow(A, ZZ())
      d = Int(d)
    end
  end
  return _postprocess_short_vectors_with_condition(
    CoeffType, A, d, denoms, gramZZ, grams, signs, target_invariants,
    short_vectors, fresh)
end

function _postprocess_short_vectors_with_condition(
    ::Type{CoeffType}, A::Union{Matrix{Int}, ZZMatrix},
    d::Union{Int, ZZRingElem}, denoms::Vector{ZZRingElem}, gramZZ::ZZMatrix,
    grams::Vector{ZZMatrix}, signs::Vector{Int}, target_invariants,
    short_vectors, fresh::Bool = false) where {CoeffType}
  divide = !isone(d)
  # The vectors of `short_vectors` may be overwritten if `fresh` says that
  # they are not shared with anything else, see `_short_vectors_with_condition`.
  reuse = fresh && A isa Matrix{Int} && size(A, 1) == size(A, 2)
  buffer = zeros(Int, reuse ? size(A, 2) : 0)
  use_buffers = A isa ZZMatrix && CoeffType === Int
  z_buf = use_buffers ? zeros_array(ZZ, nrows(A)) : nothing
  v_buf = use_buffers ? zeros_array(ZZ, ncols(A)) : nothing

  lcmd = lcm(denoms)
  sc = div.(lcmd, denoms)
  grams[1] = gramZZ # we don't need the first projection, overwrite

  # We replace the signed invariants by their signed hash
  _target_invariants_tmp = Vector{CoeffType}[]
  for i in eachindex(target_invariants)
    signi = signs[i]
    (nrm_orig, nrm_extra, weyl, v1,fix) = target_invariants[i]
    nrm_orig[1] = divexact(dot(sc, nrm_orig),lcmd)  # since we set grams[1] = gram, modifies target_invariants
    invariant = append!([weyl],v1,fix)
    if signi == -1
      invariant .= (-).(invariant)
    end
    push!(_target_invariants_tmp, invariant)
  end
  n_target_inv = length(unique(_target_invariants_tmp))
  signed_hash_seed = 0xc70d363fbd513942
  target_invariants_output = Int[]
  while true
    target_invariants_output = _signed_hash.(_target_invariants_tmp, signed_hash_seed)
    if length(unique(target_invariants_output))==n_target_inv
      break
    end
    signed_hash_seed += 1
  end

  n_out = sum(length(v) for v in values(short_vectors); init=0)
  output = Vector{Tuple{Vector{CoeffType}, Vector{CoeffType}}}(undef, n_out)
  invariants = Vector{Int}(undef, n_out)
  i = 0
  for b in keys(short_vectors)
     isempty(short_vectors[b]) && continue  # can happen for targets coming from a non-isometric lattice
    (nrm_orig, nrm_extra, weyl, v1, fix) = b
    nrm = vcat(nrm_orig, nrm_extra)
    invariant = _signed_hash(append!([weyl],v1,fix),signed_hash_seed)
    minus_invariant = -invariant
    nrm[1] = divexact(dot(sc, nrm_orig),lcmd)  # since we set grams[1] = gramL
    for z in short_vectors[b]
      i = i+1
      # Transform back to the basis of L.
      if A isa Matrix{Int}
        if reuse
          # z is not needed again: the product is written back to it
          LinearAlgebra.mul!(buffer, transpose(A), parent(z))
          vv = copyto!(parent(z), buffer)
        else
          vv = parent(z * A)
        end
        if divide
          vv .= divexact.(vv, d)
        end
      else
        if use_buffers
          z_buf .= set!.(z_buf, parent(z))
          z_exact = z_buf
          vv = v_buf
        else
          z_exact = z
          vv = zeros_array(ZZ, ncols(A))
        end
        mul!(vv, z_exact, A)
        if divide
          for x in vv
            exact, _ = divides!(x, x, d)
            exact || throw(ArgumentError("Not an exact division"))
          end
        end
      end
      vv, _sign = _canonicalize_with_data!(vv)
      if isone(_sign)
        invariants[i] = invariant
      else
        invariants[i] = minus_invariant
      end
      # all vectors of a bucket share one vector of norms
      output[i] = (convert(Vector{CoeffType}, vv), nrm)
    end
  end

  return output, invariants, target_invariants_output
end

########################################################################################
#
#            Subroutines for invariant subspace detection
#
########################################################################################
function _add_invariant_subspace_data!(::Type{CoeffType},
                                       grams::Vector{ZZMatrix},
                                       target_invariants,
                                       short_vectors,
                                       projection_ranges::Vector{UnitRange{Int}},
                                       projL_gram::Vector{ZZMatrix},
                                       Binv::ZZMatrix,
                                       targets::AbstractVector{Int}=1:nrows(Binv)) where {CoeffType}
  m = length(projection_ranges)
  rkL = nrows(Binv)
  G = zero_matrix(ZZ, rkL, rkL)
  G_work = zero_matrix(ZZ, rkL, rkL)
  found_invariant_subspace = false
  tmpZZ = ZZ()
  range_to_index = Dict{UnitRange{Int}, Int}(projection_ranges[i] => i for i in 1:m)
  for r in projection_ranges
    i = range_to_index[r]
    Gi = projL_gram[i]
    Gr = zero_matrix(ZZ, length(r), length(r))
    tmpZZMatrix1 = zero_matrix(ZZ, length(r), length(r))
    tmpZZMatrix2 = zero_matrix(ZZ, length(r), length(r))
    invariant_subspaces, rk1_invariant_subspaces = _search_invariant_subspaces(short_vectors, r)
    found_invariant_subspace = found_invariant_subspace || !isempty(invariant_subspaces) || !iszero(nrows(rk1_invariant_subspaces))
    for C in invariant_subspaces
      K = kernel(Gi*transpose(C);side=:left)
      #store vcat(C,K) in tmpZZMatrix1
      tmpZZMatrix1[1:nrows(C),:] = C
      tmpZZMatrix1[nrows(C)+1:end,:] = K
      CK_inv,_ = pseudo_inv(tmpZZMatrix1)
      toC = mul!(tmpZZMatrix1, view(CK_inv,:,1:nrows(C)),C)
      GC = mul!(tmpZZMatrix1, toC, mul!(tmpZZMatrix2, Gi,transpose!(tmpZZMatrix2,toC)))
      addmul!(Gr, GC, rand([-1,1])*rand(1:50))
    end
    # we treat the rank one subspaces separately, because
    # one matrix inverse suffices to compute all the projections at once
    C = rk1_invariant_subspaces
    if !iszero(nrows(C))
     K = kernel(Gi*transpose(C);side=:left)
     #store vcat(C,K) in tmpZZMatrix1
     tmpZZMatrix1[1:nrows(C),:] = C
     tmpZZMatrix1[nrows(C)+1:end,:] = K
     CK_inv,_ = pseudo_inv(tmpZZMatrix1)
     for l in 1:nrows(C)
        toC = view(CK_inv,:,l:l)*view(C,l:l,:)
        GC = mul!(tmpZZMatrix1,toC,mul!(tmpZZMatrix1, Gi*transpose!(tmpZZMatrix1,toC)))
        addmul!(Gr, GC, rand([-1,1])*rand(1:50))
      end
    end
    for (a, ra) in enumerate(r), (b, rb) in enumerate(r)
      G_work[ra, rb] = Gr[a, b]
    end
    Binv_r = @view Binv[:,r]
    G = add!(G, Binv_r*Gr*transpose(Binv_r))
  end

  push!(grams, G)
  for (i, t) in enumerate(targets)
    k0 = target_invariants[i]
    target_invariants[i] = (k0[1], push!(copy(k0[2]), CoeffType(G[t,t])), k0[3], k0[4], k0[5])
  end
  invariant_gram = CoeffType === ZZRingElem ? G_work : _int_matrix_with_overflow(G_work, tmpZZ)
  _refine_short_vectors_by_gram!(CoeffType, short_vectors, invariant_gram)
  return found_invariant_subspace
end

function _refine_short_vectors_by_gram!(::Type{CoeffType},
                                        D::Dict{KeyType, ValueType},
                                        invariant_gram) where {CoeffType, KeyType, ValueType <: Vector}
  Dnew = Dict{KeyType, ValueType}()
  for k in keys(D)
    for v in D[k]
      vv = __not_adj(v)
      s = CoeffType(dot(vv, invariant_gram, vv))
      new_k2 = copy(k[2])
      push!(new_k2, s)
      kk = (k[1], new_k2, k[3], k[4], k[5])
      push!(get!(() -> ValueType(), Dnew, kk), v)
    end
  end
  empty!(D)
  merge!(D, Dnew)
  @hassert :ShortVec 1 allunique(reduce(vcat, values(D); init=eltype(ValueType)[]))
  return D
end

function _vector_sums(D::Dict, projection_ranges, successive_grams)
  result = Set{Tuple{Vector{Int},UnitRange{Int}}}()
  #r = last(projection_ranges[1]) + 1
  for v in values(D)
    isempty(v) && continue
    # if the first projection w1 is zero, then the sum is zero anyways
    w = v[1]
    all(iszero, w[i] for i in projection_ranges[1]) && continue
    init = zero(__not_adj(v[1]))
    vs = ___sum(v; init)
    # project
    # the first one is already invariant anyways
    for i in 2:length(projection_ranges)
      r = projection_ranges[i]
      length(r)==1 && continue
      @inbounds all(iszero(vs[i]) for i in r) && continue
      vsr = _canonicalize!(vs[r])
      g = gcd(vsr)
      vsr = div.(vsr,g)# excludes duplicates up to sign
      push!(result, (successive_grams[i]*vsr,r))
    end
  end
  return collect(result)
end

# offset on first input
function _dot_product_with_offset(a, b, offset::Int)
  s = 0
  for i in eachindex(b)
    s += @inbounds a[i+offset] * b[i]
  end
  return s
end

function _update_targets(target_invariants, vector_sums, normalized_targets, signs)
  result = similar(target_invariants)
  n = length(result)
  for (i,v,k) in zip(1:n,normalized_targets, target_invariants)
    # Only k[5] is extended; k[1..4] can be shared safely since they are not mutated.
    new_fix = copy(k[5])
    for (vsr, r) in vector_sums
      s = _dot_product_with_offset(v, vsr, first(r)-1)
      push!(new_fix, s)
    end
    if iszero(k[1][1]) && iszero(k[5])
      # flip the sign, this is necessary, because we consider our vectors up to sign
      _,_sign = _canonicalize_with_data!(new_fix)
      normalized_targets[i] = _sign*normalized_targets[i]
      signs[i] *= _sign
    end
    kk = (k[1], k[2], k[3], k[4], new_fix)
    result[i] = kk
  end
  return result, signs
end

function _update_short_vector_dict(D::Dict{KeyType,ValueType},
                                   vector_sums::Vector{Tuple{Vector{Int},UnitRange{Int}}},
                                   target_invariants::Vector{KeyType}) where {KeyType,ValueType<:Vector}
  @hassert :ShortVec 1 allunique(reduce(vcat,values(D)))
  Dnew = Dict{KeyType,ValueType}()
  target_invariants_lookup = Set{KeyType}(target_invariants)
  if isempty(vector_sums)
    for (k, vv) in D
      k in target_invariants_lookup || continue
      append!(get!(() -> ValueType(), Dnew, k), vv)
    end
    @hassert :ShortVec 1 allunique(reduce(vcat,values(Dnew); init=eltype(ValueType)[]))
    return Dnew
  end
  for k in keys(D)
    T = Dict{Vector{Int},ValueType}()
    for v in D[k]
      h = Int[]
      for (vsr, r) in vector_sums
        s = _dot_product_with_offset(v, vsr, first(r)-1)
        push!(h, s)
      end
      push!(get!(() -> ValueType(), T, h), v)
    end
    for (h,vv) in T
      # Only k[5] is extended; k[1..4] can be shared safely since they are not mutated.
      new_k5 = copy(k[5])
      append!(new_k5, h)
      kk = (k[1], k[2], k[3], k[4], new_k5)
      if iszero(k[1][1]) && iszero(k[5])
        _,sign = _canonicalize_with_data!(new_k5)
      else
        sign = 1
      end
      if kk in target_invariants_lookup
        # do the append!get! thing because both kk and "-kk" can appear
        if sign==-1
          vv .= (-).(vv)
        end
        append!(get!(() -> ValueType(), Dnew, kk), vv)
      end
    end
  end
  @hassert :ShortVec 1 allunique(reduce(vcat,values(Dnew)))
  return Dnew
end

rank(z::GrowingSubspace) = z.rank
degree(z::GrowingSubspace) = z.degree

# satisfies _signed_hash(-x, seed) = -_signed_hash(x,seed)
function _signed_hash(x::Vector, seed::UInt)
  if iszero(x)
    return 0
  end
  x_can, sign = _canonicalize_with_data!(x)
  ret = sign*reinterpret(Int,hash(x_can, seed))
  # revert the sign change
  if sign<0
    neg!(x)
  end
  return ret
end

# for M a multiset define -M = {-x : x in M} as a multiset
# we want hash(-M) = -hash(M)  
function _signed_hash(M::MSet, seed::UInt=UInt(0))
    h = Int64(0)
    for (x, multiplicity) in M.dict
        h += reinterpret(Int, hash(multiplicity)) * reinterpret(Int, _signed_hash(x, seed))
    end
    return h
end

_signed_hash(M::MSet, h::Int) = _signed_hash(_signed_hash(M), h)

function _signed_hash(x::Int, seed::UInt=0)
  return sign(x)*reinterpret(Int, hash(abs(x), seed))
end 

# common signed hash
# _signed_hash(-x,-y) = -_signed_hash(x,y)
function _signed_hash(x::Int, y::Int)
  # canonicalize and hash the pair (x,y) 
  # than add the sign 
  if x < 0 
    return -reinterpret(Int, hash((-x,-y)))
  elseif iszero(x) && y < 0
    return -reinterpret(Int, hash((x,-y)))
  elseif iszero(x) && iszero(y)
    return 0
  else
    return reinterpret(Int, hash((x,y)))
  end
end

function neg!(x::Vector{ZZRingElem})
  for i in eachindex(x)
    @inbounds neg!(x[i])
  end
end

function Base.empty!(z::GrowingSubspace)
  z.rank = 0
  z.bits = 0
  empty!(z.generators)
  fill!(z.ranks, 0)
  foreach(empty!, z.pivots)
  return z
end

function Base.copy!(z::GrowingSubspace, y::GrowingSubspace)
  @req z.degree == y.degree "The subspaces must have the same degree"
  z.rank, z.bits = y.rank, y.bits
  copy!(z.generators, y.generators)
  copy!(z.primes, y.primes)
  copy!(z.ranks, y.ranks)
  for i in 1:length(y.primes)
    if i > length(z.echelons)
      push!(z.echelons, copy(y.echelons[i]))
      push!(z.pivots, copy(y.pivots[i]))
    else
      copyto!(z.echelons[i], y.echelons[i])
      copy!(z.pivots[i], y.pivots[i])
    end
  end
  return z
end

# The first of the primes which are used, in increasing order. They have 26
# bits: so a product of two residues has at most 52 bits, and 1024 of them
# can be added up in a machine integer before reducing.
const GROWING_SUBSPACE_PRIME = 33554467

_residue(a::Integer, p::Int) = Int64(mod(a, p))
_residue(a::ZZRingElem, p::Int) = Int64(mod(a, ZZ(p)))

# The number of bits of the squared norm of the entries of `x` which are used.
# The vectors of the targeted enumeration are adjoints, hence matrices.
function _norm_bits(x::AbstractArray{Int64}, offset::Int, n::Int)
  s = Int128(0)
  bound = Int64(2)^31
  for j in 1:n
    a = x[offset + j]
    -bound < a < bound || return nbits(sum(ZZ(x[offset + k])^2 for k in 1:n))
    s += a * a
  end
  return 128 - leading_zeros(s)
end

_norm_bits(x, offset::Int, n::Int) = nbits(sum(ZZ(x[offset + k])^2 for k in 1:n))

# Reduce `x` by the span modulo the i-th prime, into `z.work`. Return whether
# the result is non-zero, that is, whether `x` is not in that span.
function _reduce!(z::GrowingSubspace, i::Int, x, offset::Int)
  p, E, pivots, w = z.primes[i], z.echelons[i], z.pivots[i], z.work
  n = z.degree
  @inbounds for j in 1:n
    w[j] = _residue(x[offset + j], p)
  end
  # Only the pivot entry is reduced on the way. Every step adds less than
  # p^2 < 2^52 to an entry, so the entries stay non-negative and below 2^63
  # if all of them are reduced after every 1024 steps.
  steps = 0
  @inbounds for k in 1:z.ranks[i]
    c = mod(w[pivots[k]], p)
    c == 0 && continue
    c = p - c
    @simd for j in 1:n
      w[j] += c * E[j, k]
    end
    steps += 1
    if steps == 1024
      for j in 1:n
        w[j] = mod(w[j], p)
      end
      steps = 0
    end
  end
  @inbounds for j in 1:n
    w[j] = mod(w[j], p)
  end
  return any(!iszero, w)
end

# Add the non-zero vector `z.work`, which is reduced by the span modulo the
# i-th prime, to the basis of that span.
function _enlarge!(z::GrowingSubspace, i::Int)
  p, E, w = z.primes[i], z.echelons[i], z.work
  pivot = findfirst(!iszero, w)
  c = invmod(w[pivot], p)
  k = z.ranks[i] += 1
  for j in 1:z.degree
    E[j, k] = mod(c * w[j], p)
  end
  push!(z.pivots[i], pivot)
  return z
end

# Take one more prime, with the span of the generators found so far.
function _add_prime!(z::GrowingSubspace)
  p = isempty(z.primes) ? GROWING_SUBSPACE_PRIME : Int(next_prime(z.primes[end]))
  push!(z.primes, p)
  push!(z.ranks, 0)
  i = length(z.primes)
  if i > length(z.echelons)
    push!(z.echelons, zeros(Int64, z.degree, z.degree))
    push!(z.pivots, Int[])
  end
  for g in z.generators
    _reduce!(z, i, g, 0) && _enlarge!(z, i)
  end
  return z
end

@doc raw"""
    add_generator!(z::GrowingSubspace, x, offset::Int = 0) -> Bool

Add the vector with entries `x[offset + 1], ..., x[offset + degree(z)]` to
the generators of `z`. Return whether this made the span larger; exactly the
vectors for which it did are counted by `rank(z)`.

If `z` is exact, this is decided over the rationals. Let `S` be the vectors
which enlarged the span so far; they are linearly independent. If `x` is
independent of `S`, some minor `m` of size `rank(z) + 1` of `S` and `x` is
non-zero, and by Hadamard's inequality `abs(m)` is at most the product of
the norms of these vectors. The primes are taken so that their product is
larger, hence one of them does not divide `m`: modulo that prime `S` is
independent and `x` is not in its span. Conversely, if `S` is independent
modulo a prime and `x` is not in its span there, then `S` and `x` are
independent. So `x` enlarges the span if and only if this holds for one of
the primes modulo which `S` is independent.

If `z` is not exact, a single prime is used. Then a vector which is
independent of the earlier ones may be taken for dependent; the rank which
is found is the rank modulo this prime.
"""
function add_generator!(z::GrowingSubspace, x, offset::Int = 0)
  n = z.degree
  z.rank == n && return false
  if z.exact
    z.bits = max(z.bits, _norm_bits(x, offset, n))
    # A minor of size rank + 1 is smaller than 2^(bits * (rank + 1) / 2),
    # and a prime is larger than 2^25.
    while 50 * length(z.primes) < z.bits * (z.rank + 1) + 2
      _add_prime!(z)
    end
  elseif isempty(z.primes)
    _add_prime!(z)
  end
  enlarged = false
  for i in 1:length(z.primes)
    # The generators have to be independent modulo the prime.
    z.ranks[i] == z.rank || continue
    if _reduce!(z, i, x, offset)
      _enlarge!(z, i)
      enlarged = true
    end
  end
  enlarged || return false
  z.rank += 1
  z.exact && push!(z.generators, ZZRingElem[ZZ(x[offset + j]) for j in 1:n])
  return true
end

# The vectors which enlarged the span, as the rows of a matrix.
function _generators_matrix(z::GrowingSubspace)
  B = zero_matrix(ZZ, z.rank, z.degree)
  for (i, g) in enumerate(z.generators), j in 1:z.degree
    B[i, j] = g[j]
  end
  return B
end

function _search_invariant_subspaces(D::Dict, r::UnitRange{Int})
   # collects invariant subspaces of rank 1,
   # the generators of J1 are the rk 1 invariant subspaces
  subspaces = Set{ZZMatrix}()
  offset = first(r) - 1
  J1 = GrowingSubspace(r)
  J = GrowingSubspace(r)
  for vv in values(D)
    empty!(J)
    for v in vv
      add_generator!(J, v, offset)
      J.rank == J.degree && break
    end
    if 1 < J.rank < J.degree
      push!(subspaces, _generators_matrix(J))
    end
    if J.rank == 1
      add_generator!(J1, J.generators[1])
    end
    if J1.rank == degree(J1)
      break
    end
  end
  return subspaces, _generators_matrix(J1)
end

########################################################################################
#
#            Helpers
#
########################################################################################

function ___sum(V::Vector{Vector{ZZRingElem}}; init::Vector)
  if eltype(init) === Int
    @assert false
    for i in 1:length(init)
      init[i] = 0
    end
  else
    init = zero!.(init)
  end
  for i in V
    add!.(init, i)
  end
  return init
end

function ___sum(V::Vector{<:LinearAlgebra.Adjoint}; init::Vector)
  for i in V
    init .= init .+ i'
  end
  return init
end

@inline function add!(z::Vector{QQFieldElem}, x::Vector{QQFieldElem}, y::Vector{QQFieldElem})
  @inbounds for i in 1:length(x)
    z[i] = add!(z[i], x[i], y[i])
  end
  return z
end

@inline function sub!(z::Vector{QQFieldElem}, x::Vector{QQFieldElem}, y::Vector{QQFieldElem})
  @inbounds for i in 1:length(x)
    z[i] = sub!(z[i], x[i], y[i])
  end
  return z
end

function _is_integral(x::Vector{QQFieldElem}, tmp::ZZRingElem)
  return all(isone(denominator!(tmp, i)) for i in x)
end


function _denominator(v::Vector{QQFieldElem})
  z = one(ZZ)
  tmp = ZZ()
  for i in 1:length(v)
    z = lcm!(z, z, denominator!(tmp, v[i]))
  end
  return z
end

function _numerator(v::Vector{QQFieldElem})
  d = _denominator(v)
  n = length(v)
  w = zeros_array(ZZ, n)
  tmp = QQ()
  @inbounds for i in 1:n
    numerator!(w[i], mul!(tmp, d, v[i]))
  end
  return w
end


__zeros_array(::Type{ZZRingElem}, x...) = zeros_array(ZZ, x...)
__zeros_array(::Type{Int}, x...) = zeros(Int, x)'
__vcat(x::Vector{ZZRingElem},y::Vector{ZZRingElem}) = vcat(x,y) # append! does not work
function __vcat(x::LinearAlgebra.Adjoint{Int64, Vector{Int64}}, y::LinearAlgebra.Adjoint{Int64, Vector{Int64}})
  px = parent(x)
  py = parent(y)
  z = Vector{Int}(undef, length(px) + length(py))
  copyto!(z, 1, px, 1, length(px))
  copyto!(z, length(px) + 1, py, 1, length(py))
  return adjoint(z)
end
# For ZZRingElem: vcat copies references to mutable objects, so must deepcopy before vcat.
# For Int: vcat already copies immutable Int values, so no deepcopy needed.
@inline __copy_before_vcat(x::Vector{ZZRingElem}) = deepcopy(x)
@inline __copy_before_vcat(x::LinearAlgebra.Adjoint{Int64, Vector{Int64}}) = x
# For ZZRingElem keys in Dict: elements are mutable, so deepcopy needed.
# For Int keys: elements are immutable, copy suffices.
@inline __copy_vector_key(k::Vector{Int}) = copy(k)
@inline __copy_vector_key(k::Vector{ZZRingElem}) = deepcopy(k)



@inline __vcat_neg(x::Vector{ZZRingElem}, y::Vector{ZZRingElem}) = __vcat(x, -y)

function __vcat_neg(x::LinearAlgebra.Adjoint{Int64, Vector{Int64}}, y::LinearAlgebra.Adjoint{Int64, Vector{Int64}})
  px = parent(x)
  py = parent(y)
  nx = length(px)
  ny = length(py)
  z = Vector{Int}(undef, nx + ny)
  copyto!(z, 1, px, 1, nx)
  @inbounds for i in 1:ny
    z[nx + i] = -py[i]
  end
  return adjoint(z)
end

function dot!(v::Vector{Int}, gram::Matrix{Int}, w::Vector{Int}, tmp::Vector{Int})
  LinearAlgebra.mul!(tmp, gram, w)
  return dot(tmp, v)
end

@inline function __mul_mod!(u::Vector{S}, v::Vector{S}, A, moduli::Vector{S}) where {S<:ZZRingElem}
  #@assert length(v) == nrows(A)
  #@assert ncols(A)==length(moduli)==length(u)
  u = mul!(u, v, A)
  return mod!.(u, moduli)
end

# The entries of column i of A have to be residues modulo moduli[i].
@inline function __mul_mod!(u::S, v::S, A::Matrix{Int}, moduli::S) where {S<:LinearAlgebra.Adjoint{Int, Vector{Int}}}
  #@assert length(v) == nrows(A)
  #@assert ncols(A)==length(moduli)==length(u)
  # The moduli can be close to typemax(Int), so that v*A may overflow before
  # it is reduced. No partial sum does if the sum of the absolute values of
  # the entries of v, times the largest modulus, fits.
  size = Int128(0)
  for x in v
    size += abs(Int128(x))
  end
  if size <= div(typemax(Int), maximum(moduli; init = 1))
    u = LinearAlgebra.mul!(u, v, A)
    u .= mod.(u, moduli)
  else
    # With 128 bits and a reduction after every product: the sum stays below
    # the modulus, and a product of two machine integers below 2^126.
    for i in 1:length(u)
      m = moduli[i]
      acc = Int128(0)
      for k in 1:length(v)
        acc = mod(acc + widemul(v[k], A[k, i]), m)
      end
      u[i] = Int(acc)
    end
  end
  return u'
end


@inline function __neg_mod!(u::S, v::S, moduli::S) where {S<:Vector{ZZRingElem}}
  #@assert length(u) == length(v)
  return mod!.(neg!.(u,v), moduli)
end

@inline function __neg_mod!(u::S, v, moduli::S) where {S<:LinearAlgebra.Adjoint{Int, Vector{Int}}}
  pu = parent(u)
  pv = v isa LinearAlgebra.Adjoint ? parent(v) : v
  pm = parent(moduli)
  @inbounds for i in eachindex(pu)
    pu[i] = mod(-pv[i], pm[i])
  end
  return pu
end

@inline __not_adj(x::Vector{ZZRingElem}) = x
@inline __not_adj(x) = x'

_to_VectorType(::Type{ZZRingElem}, x::Vector{QQFieldElem}) = ZZ.(x)
_to_VectorType(::Type{Int}, x::Vector{QQFieldElem}) = (Int.(ZZ.(x)))'

# C = CholeskyIntegralDenom(G)
# __short_vectors_it(G, lb, ub; chol = C)
function __short_vectors_it(G::ZZMatrix, lb, ub; chol = CholeskyIntegralDenom(G))
  sv = __enumerate_gram(FinckePohstIntIterCtx, G, lb, ub, Int, identity, identity, Int; chol)
  return sv
end

function __short_vectors(G::ZZMatrix, lb, ub; chol = CholeskyIntegralDenom(G))
  #sv = __enumerate_gram(FinckePohstIntIterCtx, G, lb, ub, Int, identity, identity, Int)
  sv = __enumerate_gram(FinckePohstInt, G, lb, ub, Int, identity, identity, Int; chol)
  return sv
end



# type piracy

function integral_split(x::ZZMatrix, R::ZZRing)
  return x, one(ZZ)
end




function _short_vectors_with_condition_direct(L::ZZLat; use_projections=true, use_dual=false, search_invariant_subspace=false, search_fixed_vectors=true)
  tmpZZ = ZZ()
  G, _ = _integral_split_gram(L)
  GInt = _int_matrix_with_overflow(G, tmpZZ)
  chol = CholeskyIntegralDenom(G)
  sv2 = __short_vectors(G, nothing, 2; chol)
  #sv = __short_vectors(G, nothing, maxL)
  #sv2 = @inbounds [i[1] for i in sv if i[2]==2]
  fundamental_roots = _fundamental_roots(sv2, GInt)

  V = ambient_space(L)
  n = rank(L)

  root_types, fundamental_roots = _root_lattice_recognition_fundamental(L, [matrix(ZZ, 1, n, i) for i in fundamental_roots])
  fixed_space, isotypic_coinvariant_space, weyl_vector, root_orbits = _weyl_group(L, root_types, fundamental_roots)
  if use_projections
    R_fix = lattice(V, fixed_space; is_basis=true, check=false)
    R_cofix = [lattice(V, b; is_basis=true, check=false) for b in isotypic_coinvariant_space]
    R = reduce(vcat, fundamental_roots; init=zero_matrix(ZZ, 0, rank(L)))
    Rperp = ZZLat[lattice(V, b; is_basis=true, check=false) for b in _successive_sublattices(G, kernel(G*transpose(R); side=:left))]
    successive_sublattices = append!([R_fix], R_cofix, Rperp)
    @vprintln :ShortVec 1 "largest successive sublattice of rank $(maximum(rank.(successive_sublattices)[2:end]))"
    grams = _grams_proj(L, successive_sublattices; split_further=use_dual)[end]
  else
    grams = ZZMatrix[]
  end


  return __short_vectors_with_condition_direct(G, GInt, grams, fixed_space, root_types, fundamental_roots, chol;
                                               search_invariant_subspace,
                                               search_fixed_vectors)
end


function __short_vectors_with_condition_direct(G::ZZMatrix, GInt::Matrix{Int}, grams::Vector{ZZMatrix}, fixed_space::ZZMatrix, root_types, fundamental_roots, chol; search_invariant_subspace=false, search_fixed_vectors=true)

  tmpZZ = ZZ()
  n = nrows(GInt)
  maxL = Int(maximum(diagonal(G))) # catches overflows
  fixed_space_dual = _int_matrix_with_overflow(fixed_space, tmpZZ)*GInt
  gramsInt = [_int_matrix_with_overflow(g, tmpZZ) for g in grams]
  if length(grams)>0 && !iszero(grams[1])
    gram2 = gramsInt[1]
    # try compression
    for i in 2:length(grams)
      grams_i = gramsInt[i]
      m = maximum(grams_i[i,i] for i in 1:n)
      gram2 = (m+1)*gram2 + grams_i
    end
    if maximum(gram2[i,i] for i in 1:n)>2^15
      gram2 = sum(rand([-1,1])*rand(1:15)*g for g in gramsInt)
    end
  else
    gram2 = zero(GInt)
  end
  use_projections = length(grams)>0


  target = Vector{Tuple{Vector{Int},Int,Int}}()
  for i in 1:n
    i1 = _canonicalize!(fixed_space_dual[:, i])
    i2 = GInt[i,i]
    i3 = gram2[i,i]
    k = (i1, i2, i3)
    push!(target, k)
  end
  target_1 = Set(i[1] for i in target)
  target_2 = Set(i[2] for i in target)
  target_12 = Set(i[1:2] for i in target)
  target_123 = Set(target)
  D = Dict{Tuple{Vector{Int},Int,Int},Vector{Vector{Int}}}()
  f = nrows(fixed_space_dual)
  vfix_buf = Vector{Int}(undef, f)
  tmp_gram2_v = Vector{Int}(undef, n)
  for (v, sq) in __short_vectors_it(G, nothing, maxL; chol)
    #sq in target_2 || continue
    # we have the list of vectors only up to sign
    # take the representative with canonicalized vfix
    LinearAlgebra.mul!(vfix_buf, fixed_space_dual, v)
    _, si = _canonicalize_with_data!(vfix_buf)
    if !isone(si)
      neg!(v)
    end
    vfix_buf in target_1 || continue
    (vfix_buf, sq) in target_12 || continue
    if use_projections
      i3 = dot!(v, gram2, v, tmp_gram2_v)
       # if we take vector sums, we use the bad vectors for the sums and discard them after
       search_fixed_vectors || (vfix_buf, sq, i3) in target_123 || continue
    else
      i3 = 0
    end
    vfix = copy(vfix_buf)
    k = (vfix, sq, i3)
    push!(get!(D, k, Vector{Int}[]), copy(v))
  end

  vector_sums = Vector{Int}[]
  if search_fixed_vectors
    Dnew = Dict{Tuple{Vector{Int},Int,Int},Vector{Vector{Int}}}()
    while length(Dnew) != length(D)
      vector_sums = [GInt*sum(a) for (k,a) in D if !iszero(k[1])]
      empty!(Dnew)
      # update targets using the vector sums
      ns = length(vector_sums)
      vfix_ext_buf = Vector{Int}(undef, f + ns)
      for i in 1:n
        @inbounds for l in 1:f; vfix_ext_buf[l] = fixed_space_dual[l, i]; end
        @inbounds for (j, w) in enumerate(vector_sums); vfix_ext_buf[f+j] = w[i]; end
        tfix = _canonicalize!(copy(vfix_ext_buf))
        target[i] = (tfix, target[i][2], target[i][3])
      end
      target_set = Set(target)
      # update the keys using vector sums and filter vectors
      for k in keys(D)
        (i1,i2,i3) = k
        for v in D[k]
          @inbounds copyto!(vfix_ext_buf, 1, i1, 1, f)
          @inbounds for (j, w) in enumerate(vector_sums); vfix_ext_buf[f+j] = dot(v, w); end
          _, si = _canonicalize_with_data!(vfix_ext_buf)
          if !isone(si)
            v = neg!(v)
          end
          vfix_ext = copy(vfix_ext_buf)
          kv = (vfix_ext, i2, i3)
          kv in target_set || continue
          push!(get!(Dnew, kv, Vector{Int}[]), v)
          @inbounds copyto!(vfix_ext_buf, 1, i1, 1, f)
        end
      end
      D, Dnew = Dnew, D
    end
  end
  if search_invariant_subspace
    gram3 = _invariant_subspace_direct(G, D)
    m3 = maximum(gram3[i,i] for i in 1:n)
    gram2 = (m3+1)*gram2 + gram3
    Dnew = Dict{Tuple{Vector{Int},Int,Int},Vector{Vector{Int}}}()
    for k in keys(D)
      (i1,i2,i3) = k
      for v in D[k]
        tmp_gram2_v = LinearAlgebra.mul!(tmp_gram2_v, gram2, v)
        i3 = dot(v, tmp_gram2_v)
        kv = (i1,i2,i3)
        push!(get!(Dnew, kv, Vector{Int}[]), v)
      end
    end
    D = Dnew
    target_norm = [gram2[i,i] for i in 1:n]
    for i in 1:n
      (i1,i2,i3) = target[i]
      i3 = gram2[i,i]
      k = (i1,i2,i3)
      target[i]
    end
  end

  # compress the two gram matrices into one
  seed = UInt(0xc70d363fbd513942)
  l = sum(length.(values(D)))
  vector_set = Vector{Tuple{Vector{Int},Vector{Int}}}(undef, l)
  invariants = Vector{Int}(undef, l)
  i = 0
  for (k,vs) in D
    kk = [k[2],k[3]]
    for v in vs
      i = i+1
      v, si = _canonicalize_with_data!(v)
      vector_set[i] = (v, copy(kk))
      invariants[i] = si*_signed_hash(k[1], seed)
    end
  end
  # redo the target invariants to include the sign

  target_invariant = Vector{Int}(undef, n)
  mf = length(vector_sums)+nrows(fixed_space_dual)
  inv_tmp = Vector{Int}(undef, mf)
  for i in 1:n
    copyto!(inv_tmp, 1, fixed_space_dual[:, i])
    k = nrows(fixed_space_dual)
    for j in 1:length(vector_sums)
      inv_tmp[k+j] = vector_sums[j][i]
    end
    target_invariant[i] = _signed_hash(inv_tmp, seed)
  end
  vs = vector_sums
  target_invariant = [_signed_hash(append!(fixed_space_dual[:, i], [v[i] for v in vs]), seed) for i in 1:n]
  weyl_group_order = _weyl_group_order(root_types)
  grams = ZZMatrix[G, matrix(ZZ,gram2)]

  if get_assertion_level(:ShortVec) > 1
    @assert length(unique((vector_set))) == length(vector_set)
    n = nrows(G)
    CoeffType = Int; mode=:auto
    target_norms = [[CoeffType(grams[i][j,j]) for i in 1:length(grams)] for j in 1:n]
    c = 0
    for (v, n) in vector_set
      @assert all(dot(v, grams[i], v) == n[i] for i in 1:length(grams)) "norms do not match with gram matrices"
      if mode==:auto
        #@assert n in target_norms
        if n in target_norms
          c +=1
        end
      end
    end
    # This test makes sense only in automorphism mode
    if mode == :auto
      E = CoeffType.(identity_matrix(ZZ, n))
      for i in 1:n
        ei = E[i,:]
        @assert any(ei==j[1] ||-ei==j[1] for j in vector_set) "Basis vector e_$i is missing"
        j = findfirst(==(ei), first.(vector_set))
      end
    end
  end
  @vprintln :ShortVec 1 "computed $(length(vector_set)) target vectors"
  @assert length(invariants) == length(vector_set)
  return vector_set, grams, (invariants, target_invariant), weyl_group_order, fundamental_roots
end

function _invariant_subspace_direct(Gi, short_vectors)
  n = nrows(Gi)
  r = 1:n
  G = zero_matrix(ZZ,n , n)
  G_work = zero_matrix(ZZ, n, n)
  found_invariant_subspace = false
  tmpZZ = ZZ()
  Gr = zero_matrix(ZZ, n, n)
  tmpZZMatrix1 = zero_matrix(ZZ, n, n)
  tmpZZMatrix2 = zero_matrix(ZZ, n, n)
  invariant_subspaces, rk1_invariant_subspaces = _search_invariant_subspaces(short_vectors, r)
  found_invariant_subspace = found_invariant_subspace || !isempty(invariant_subspaces) || !iszero(nrows(rk1_invariant_subspaces))
  for C in invariant_subspaces
    K = kernel(Gi*transpose(C);side=:left)
    #store vcat(C,K) in tmpZZMatrix1
    tmpZZMatrix1[1:nrows(C),:] = C
    tmpZZMatrix1[nrows(C)+1:end,:] = K
    CK_inv,_ = pseudo_inv(tmpZZMatrix1)
    toC = mul!(tmpZZMatrix1, view(CK_inv,:,1:nrows(C)),C)
    GC = mul!(tmpZZMatrix1, toC, mul!(tmpZZMatrix2, Gi,transpose!(tmpZZMatrix2,toC)))
    addmul!(Gr, GC, rand([-1,1])*rand(1:50))
  end
  # we treat the rank one subspaces separately, because
  # one matrix inverse suffices to compute all the projections at once
  C = rk1_invariant_subspaces
  if !iszero(nrows(C))
    K = kernel(Gi*transpose(C);side=:left)
    #store vcat(C,K) in tmpZZMatrix1
    tmpZZMatrix1[1:nrows(C),:] = C
    tmpZZMatrix1[nrows(C)+1:end,:] = K
    CK_inv,_ = pseudo_inv(tmpZZMatrix1)
    for l in 1:nrows(C)
      toC = view(CK_inv,:,l:l)*view(C,l:l,:)
      GC = mul!(tmpZZMatrix1,toC,mul!(tmpZZMatrix1, Gi*transpose!(tmpZZMatrix1,toC)))
      addmul!(Gr, GC, rand([-1,1])*rand(1:50))
    end
  end
  return _int_matrix_with_overflow(Gr, tmpZZ)
end
