##########################################################################################################
#
#  Conductors for normal extensions of normal fields
#
##########################################################################################################

function tame_conductors_degree_2(O::AbsSimpleNumFieldOrder, bound::ZZRingElem; unramified_outside::Vector{ZZRingElem} = ZZRingElem[])
  K = nf(O)
  d = degree(O)
  b1 = Int(iroot(bound,d))
  ram_primes = ramified_primes(O)
  sort!(ram_primes)
  filter!(x -> x!=2, ram_primes)
  list = squarefree_up_to(b1, coprime_to = vcat(ram_primes,2), prime_base = unramified_outside)

  extra_list = Tuple{Int, ZZRingElem}[(1,ZZRingElem(1))]
  for q in ram_primes
    if !isempty(unramified_outside) && !(q in unramified_outside)
      continue
    end
    tr = prime_decomposition_type(O, Int(q))
    e = tr[1][2]
    nq = ZZRingElem(q)^(divexact(d,e))
    # Norm contributions need not increase with q.
    if nq > bound
      continue
    end
    l=length(extra_list)
    for i = 1:l
      n = extra_list[i][2]*nq
      if n > bound
        continue
      end
      push!(extra_list, (extra_list[i][1]*q, n))
    end
  end

  final_list=Tuple{Int,ZZRingElem}[]
  l = length(list)
  for (el,norm) in extra_list
    for i=1:l
      if ZZRingElem(list[i])^d*norm>bound
        continue
      end
      push!(final_list, (list[i]*el, ZZRingElem(list[i])^d*norm))
    end
  end
  return final_list

end

struct TameConductorsIterator{F}
  squarefree::SquarefreeIterator{F}
  degree::Int
  weight_exponent::Int
  norm_bound::ZZRingElem
  ramified_primes::Vector{Int}
  ramified_norms::Vector{ZZRingElem}
end

@doc raw"""
    tame_conductors_degree_2_iterator(O::AbsSimpleNumFieldOrder, bound::IntegerUnion;
                                     unramified_outside = ZZRingElem[])

Return an iterator over tame conductor candidates `(m, norm(radical(m*O)))`
of norm at most `bound` for abelian extensions with Galois group of exponent 2.
Assume that `O` is maximal and `nf(O)` is normal. A nonempty `unramified_outside`
restricts the prime divisors of `m`.
"""
function tame_conductors_degree_2_iterator(O::AbsSimpleNumFieldOrder,
    bound::IntegerUnion;
    unramified_outside::AbstractVector{<:IntegerUnion} = ZZRingElem[])
  return conductors_tame_iterator(O, 2, bound; unramified_outside)
end

@doc raw"""
    conductors_tame_iterator(O::AbsSimpleNumFieldOrder, n::Int,
                            bound::IntegerUnion;
                            unramified_outside = ZZRingElem[])

Return an iterator over tame conductor candidates `(m, w)` coprime to `n`,
with `w <= bound`, for abelian extensions of exponent `n >= 2`. Here
`w = norm(radical(m*O))^((p - 1)*div(n, p))`, where `p` is the smallest prime
divisor of `n`. Assume that `O` is maximal and `nf(O)` is normal. A nonempty
`unramified_outside` restricts the prime divisors of `m`.
"""
function conductors_tame_iterator(O::AbsSimpleNumFieldOrder, n::Int,
    bound::IntegerUnion;
    unramified_outside::AbstractVector{<:IntegerUnion} = ZZRingElem[])
  return _conductors_tame_iterator(O, n, ZZRingElem(bound),
                                   ZZRingElem[p for p in unramified_outside])
end

# Sieve squarefree products coprime to n and the discriminant, filtering primes
# by admissibility. For each product, traverse the ramified-prime products
# depth first, pruning by the radical norm bound iroot(bound, e).
# Raise norms to e only when returning a candidate.
function _conductors_tame_iterator(O::AbsSimpleNumFieldOrder, n::Int,
    bound::ZZRingElem, unramified_outside::Vector{ZZRingElem})
  @req n >= 2 "The exponent must be at least 2"
  @req bound >= 0 "The bound must be nonnegative"
  exponent = ZZ(n)
  wild_primes = prime_divisors(n)
  pmin = minimum(wild_primes)
  # C. Sircana, On the construction of number fields with solvable Galois
  # group (PhD thesis), Section 1.4.1, before Lemma 1.36.
  # https://kluedo.ub.rptu.de/files/6407/Dissertation_Sircana.pdf
  e = (pmin - 1)*divexact(n, pmin)
  # Sieve by the radical norm and raise it to e only for returned candidates.
  norm_bound = iroot(bound, e)
  d = degree(O)
  b = iroot(norm_bound, d)
  @req fits(Int, b) "The squarefree bound must fit in Int"
  ram_primes = ramified_primes(O)
  filter!(q -> q <= norm_bound && !is_divisible_by(exponent, q), ram_primes)
  sort!(ram_primes)
  # Refine Lemma 1.35 using the group exponent n: the tame inertia order
  # divides both n and p^f - 1.
  prime_filter = p -> begin
    !isone(gcd(n, p - 1)) && return true
    d == 1 && return false
    f = prime_decomposition_type(O, p)[1][1]
    return !is_coprime(powermod(ZZ(p), f, exponent) - 1, exponent)
  end
  # Odd primes are automatically admissible when n is even.
  squarefree = squarefree_up_to_iterator(Int(b);
    coprime_to = vcat(ram_primes, wild_primes),
    prime_base = unramified_outside,
    prime_filter = iseven(n) ? nothing : prime_filter)

  primes = Int[]
  norms = ZZRingElem[]
  for q in ram_primes
    if !isempty(unramified_outside) && !(q in unramified_outside)
      continue
    end
    f, r = prime_decomposition_type(O, Int(q))[1]
    k = divexact(d, r)
    if q <= iroot(norm_bound, k) &&
       !is_coprime(powermod(q, f, exponent) - 1, exponent)
      push!(primes, Int(q))
      push!(norms, q^k)
    end
  end
  return TameConductorsIterator(squarefree, d, e, norm_bound, primes, norms)
end

Base.IteratorSize(::Type{<:TameConductorsIterator}) = Base.SizeUnknown()
Base.eltype(::Type{<:TameConductorsIterator}) = Tuple{Int, ZZRingElem}

function Base.iterate(it::TameConductorsIterator)
  r = iterate(it.squarefree)
  r === nothing && return nothing
  m, squarefree_state = r
  n = ZZ(m)^it.degree
  stack = Tuple{Int, Int, ZZRingElem}[(1, m, n)]
  return (m, n^it.weight_exponent), (squarefree_state, stack)
end

function Base.iterate(it::TameConductorsIterator, state)
  squarefree_state, stack = state

  # Traverse the ramified-prime products, pruning by the norm bound.
  while !isempty(stack)
    i, m, n = pop!(stack)
    while i <= length(it.ramified_primes)
      nn = n*it.ramified_norms[i]
      if nn <= it.norm_bound
        push!(stack, (i + 1, m, n))
        mm = Base.checked_mul(m, it.ramified_primes[i])
        push!(stack, (i + 1, mm, nn))
        return (mm, nn^it.weight_exponent), (squarefree_state, stack)
      end
      i += 1
    end
  end

  # Start the next squarefree part.
  r = iterate(it.squarefree, squarefree_state)
  r === nothing && return nothing
  m, squarefree_state = r
  n = ZZ(m)^it.degree
  push!(stack, (1, m, n))
  return (m, n^it.weight_exponent), (squarefree_state, stack)
end

function squarefree_for_conductors(O::AbsSimpleNumFieldOrder, n::Int, deg::Int; coprime_to::Vector{ZZRingElem}=ZZRingElem[], prime_base::Vector{ZZRingElem} = ZZRingElem[])

  sqf = trues(n)
  primes = trues(n)


  #remove primes that can be wildly ramified or
  #that are ramified in the base field
  for x in coprime_to
    if x > n
      continue
    end
    el = Int(x)
    t = el
    while t <= n
      @inbounds sqf[t]=false
      @inbounds primes[t]=false
      t += el
    end
  end

  #sieving procedure

  if !(2 in coprime_to)
    dt = prime_decomposition_type(O,2)
    if isone(gcd(2^dt[1][1]-1, deg))
      j = 2
      while j <= n
        @inbounds sqf[j] = false
        @inbounds primes[j] = false
        j += 2
      end
    else
      i=2
      s=4
      while s <= n
        @inbounds primes[s] = false
        s+=2
      end
      s=4
      while s <= n
        @inbounds sqf[s] = false
        s+=4
      end
    end
  end
  i = 3
  b = isqrt(n)
  while i <= b
    if primes[i]
      if gcd(i-1, deg) != 1 && (!isempty(prime_base) && (i in prime_base))
        j = i
        while j <= n
          @inbounds primes[j] = false
          j += i
        end
        j = i^2
        t = j
        while j <= n
          @inbounds sqf[j] = false
          j += t
        end
      else
        dt = prime_decomposition_type(O, i)
        if gcd(deg, i^dt[1][1]-1) == 1 || (!isempty(prime_base) && !(i in prime_base))
          j = i
          while j <= n
           @inbounds primes[j] = false
           @inbounds sqf[j] = false
           j+=i
          end
        else
          j=i
          while j <= n
            @inbounds primes[j]=false
            j+=i
          end
          j=i^2
          t=j
          while j<= n
            @inbounds sqf[j]=false
            j+=t
          end
        end
      end
    end
    i+=2
  end
  while i<=n
    if primes[i] && gcd(i-1, deg) == 1
      dt=prime_decomposition_type(O,i)
      if gcd(deg, i^dt[1][1]-1) == 1 || (!isempty(prime_base) && !(i in prime_base))
        @inbounds sqf[i]=false
        j=i
        while j <= n
         @inbounds sqf[j]=false
         j+=i
        end
      end
    end
    i+=2
  end

  if degree(O)==1
    i=2
    while i<=length(sqf)
      @inbounds sqf[i]=false
      i+=4
    end
  end
  return Int[i for i=1:length(sqf) if sqf[i]]
end


function conductors_tame(O::AbsSimpleNumFieldOrder, n::Int, bound::ZZRingElem; unramified_outside::Vector{ZZRingElem} = ZZRingElem[])

  if n == 2
    return tame_conductors_degree_2(O, bound, unramified_outside = unramified_outside)
  end
  #
  #  First, conductors coprime to the ramified primes and to the
  #  degree of the extension we are searching for.
  #
  d = degree(O)
  K = nf(O)
  wild_ram = prime_divisors(n)
  ram_primes = ramified_primes(O)
  filter!(x -> !is_divisible_by(ZZRingElem(n),x), ram_primes)
  sort!(ram_primes)
  coprime_to = vcat(ram_primes, wild_ram)
  m = minimum(wild_ram)
  k = divexact(n, m)
  e = Int((m-1)*k)
  b1 = Int(iroot(bound, degree(O)*e))
  list = squarefree_for_conductors(O, b1, n, coprime_to = coprime_to, prime_base = unramified_outside)

  extra_list = Tuple{Int, ZZRingElem}[(1, ZZRingElem(1))]
  for _q in ram_primes
    q = ZZ(_q)
    if !isempty(unramified_outside) && !(q in unramified_outside)
      continue
    end
    tr = prime_decomposition_type(O, Int(q))
    f = tr[1][1]
    nq = q^f
    if is_coprime(nq - 1, ZZRingElem(n))
      continue
    end
    nq = nq^(length(tr)*e)
    if nq > bound
      continue
    end
    l = length(extra_list)
    for i=1:l
      no = extra_list[i][2]*nq
      if no > bound
        continue
      end
      push!(extra_list, (extra_list[i][1]*q, no))
    end
  end

  final_list = Tuple{Int, ZZRingElem}[]
  l = length(list)
  e = Int((m-1)*k)
  for (el,norm) in extra_list
    for i=1:l
      if (list[i]^(e*d)) * norm > bound
        continue
      end
      push!(final_list, (list[i]*el, (ZZRingElem(list[i])^(e*d))*norm))
    end
  end

  return final_list
end

function _wild_conductor_exponent_bound(n::Int, expo::Int, q::ZZRingElem,
    sq::ZZRingElem, r::Int, bound::ZZRingElem)
  v = valuation(expo, q)
  qv = q^v
  # Bound the discriminant valuation in the cyclic subextension of degree q^v.
  # Sircana's thesis, Lemmas 1.37-1.39 and Proposition 1.40.
  obound = flog(iroot(bound, Int(divexact(n, qv))), sq)
  nbound = qv + r*v*qv - 1
  bound_max_exp = div(min(nbound, obound), (q - 1)*q^(v - 1))

  # Bound from the ramification groups.
  ram_groups_bound = div(r*qv, q - 1) - divexact(qv - q, q - 1) + v
  return min(ram_groups_bound, bound_max_exp)
end

struct _ConductorPrimeOptions
  # Rational prime if tame inertia is possible, otherwise 1.
  tame_factor::Int
  # All prime ideals above this prime receive the chosen wild exponent.
  primes::Vector{AbsSimpleNumFieldOrderIdeal}
  # Pairs of conductor exponent and pruning weight. Exponent 0 skips the
  # prime, exponent 1 is tame, and larger exponents are wild.
  choices::Vector{Tuple{Int, ZZRingElem}}
end

# Sieve the part coprime to the group order. For each candidate, traverse the
# choices at primes dividing the order depth first, pruning by the product of
# the weights as in conductors. Build the wild exponent dictionary only when
# yielding a candidate.
struct ConductorsIterator{F}
  tame::TameConductorsIterator{F}
  # Local conductor exponents and weights at primes dividing the group order.
  # Keep one entry per rational prime with a nonzero admissible exponent.
  prime_options::Vector{_ConductorPrimeOptions}
  bound::ZZRingElem
end

@doc raw"""
    conductors_iterator(O::AbsSimpleNumFieldOrder, a::Vector{Int},
                        bound::IntegerUnion, tame::Bool = false;
                        unramified_outside = ZZRingElem[])

Return an iterator over conductor candidates for abelian extensions $L/K$
with invariants `a` in Smith normal form and relative discriminant norm at
most `bound`. Here `K = nf(O)`. Assume that `O` is maximal and that both
$K/\mathbf{Q}$ and $L/\mathbf{Q}$ are normal.

Each candidate is a pair consisting of the squarefree tame part and a
dictionary of wild conductor exponents. Set `tame = true` to omit wild
choices. A nonempty `unramified_outside` restricts the rational primes.
"""
function conductors_iterator(O::AbsSimpleNumFieldOrder, a::Vector{Int},
    bound::IntegerUnion, tame::Bool = false;
    unramified_outside::AbstractVector{<:IntegerUnion} = ZZRingElem[])
  @req !isempty(a) && last(a) >= 2 "The group exponent must be at least 2"
  @req all(>(0), a) && _issnf(a) "The group invariants must be positive and in Smith normal form"
  @req bound >= 0 "The bound must be nonnegative"
  B = ZZ(bound)
  group_order = prod(ZZ, a)
  @req fits(Int, group_order) "The group order must fit in Int"
  n = Int(group_order)
  expo = last(a)
  tame_it = conductors_tame_iterator(O, expo, iroot(B, divexact(n, expo));
                                    unramified_outside)

  # Store the choices at each prime dividing n. Combine them during iteration.
  prime_options = _ConductorPrimeOptions[]
  for p in prime_divisors(expo)
    if p > B || (!isempty(unramified_outside) && !(p in unramified_outside))
      continue
    end
    lp = prime_decomposition(O, p)
    P, r = first(lp)
    pp = ZZ(p)
    sq = pp^divexact(degree(O), r)
    limit = flog(B, sq)
    iszero(limit) && continue

    # A wild choice also carries the tame factor when tame inertia is possible.
    h = gcd(norm(P, copy = false) - 1, expo)
    tame_factor = isone(h) ? 1 : p
    choices = Tuple{Int, ZZRingElem}[(0, ZZ(1))]
    if !isone(h)
      k = Int(minimum(prime_divisors(h)))
      e = (k - 1)*divexact(n, k)
      if e <= limit
        push!(choices, (1, sq^e))
      end
    end
    if !tame
      e = (p - 1)*divexact(n, p)
      max_exp = min(div(limit, e),
                    _wild_conductor_exponent_bound(n, expo, pp, sq, r, B))
      for i in 2:Int(max_exp)
        push!(choices, (i, sq^(i*e)))
      end
    end
    if length(choices) > 1
      push!(prime_options, _ConductorPrimeOptions(tame_factor, first.(lp), choices))
    end
  end
  return ConductorsIterator(tame_it, prime_options, B)
end

Base.IteratorSize(::Type{<:ConductorsIterator}) = Base.SizeUnknown()
Base.eltype(::Type{<:ConductorsIterator}) =
  Tuple{Int, Dict{AbsSimpleNumFieldOrderIdeal, Int}}

function Base.iterate(it::ConductorsIterator)
  next = iterate(it.tame)
  next === nothing && return nothing
  (m, w), tame_state = next
  # Use the same tame weight as the final merge in conductors.
  stack = Tuple{Int, ZZRingElem}[(1, div(it.bound, w))]
  return iterate(it, (m, tame_state, stack))
end

function Base.iterate(it::ConductorsIterator, state)
  m, tame_state, stack = state
  while true
    if isempty(stack)
      next = iterate(it.tame, tame_state)
      next === nothing && return nothing
      (m, w), tame_state = next
      push!(stack, (1, div(it.bound, w)))
    end

    # Each frame stores the next choice and the budget at its depth.
    depth = length(stack)
    if depth > length(it.prime_options)
      pop!(stack)
      conductor = m
      wild = Dict{AbsSimpleNumFieldOrderIdeal, Int}()
      for i in eachindex(it.prime_options)
        local_options = it.prime_options[i]
        e, _ = local_options.choices[stack[i][1] - 1]
        iszero(e) && continue
        conductor = Base.checked_mul(conductor, local_options.tame_factor)
        if e > 1
          for P in local_options.primes
            wild[P] = e
          end
        end
      end
      return (conductor, wild), (m, tame_state, stack)
    end

    choice, budget = last(stack)
    choices = it.prime_options[depth].choices
    if choice > length(choices)
      pop!(stack)
      continue
    end
    _, w = choices[choice]
    stack[depth] = (choice + 1, budget)
    if w <= budget
      push!(stack, (1, div(budget, w)))
    end
  end
end

function conductors(O::AbsSimpleNumFieldOrder, a::Vector{Int}, bound::ZZRingElem, tame::Bool=false; unramified_outside::Vector{ZZRingElem} = ZZRingElem[])

  #Careful: I am assuming that a is in snf!
  K = nf(O)
  d = degree(O)
  n = prod(a)
  expo = a[end]
  wild_ram = prime_divisors(n)

  #
  # First, conductors for tamely ramified extensions
  #
  bound_tame = iroot(bound, divexact(n, expo))
  list = conductors_tame(O, expo, bound_tame, unramified_outside = unramified_outside)

  #
  # Now include conductor factors at primes dividing the degree.
  #
  wild_list = Tuple{Int, Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}, ZZRingElem}[(1, Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}(), ZZRingElem(1))]
  for _q in wild_ram
    q = ZZ(_q)
    if !isempty(unramified_outside) && !(q in unramified_outside)
      continue
    end
    lp = prime_decomposition(O, Int(q))
    FqPolyRepFieldElem = divexact(d, lp[1][2]*length(lp))
    l = length(wild_list)
    sq = q^(divexact(d,lp[1][2])) #norm of the squarefree part of the integer q
    # Primes dividing n can still ramify tamely: Sircana's PhD thesis,
    # Lemma 1.35. The weight follows the discussion before Lemma 1.36.
    # https://kluedo.ub.rptu.de/files/6407/Dissertation_Sircana.pdf
    nisc = gcd(q^FqPolyRepFieldElem - 1, ZZRingElem(expo))
    if nisc != 1
      fnisc = minimum(prime_divisors(nisc))
      nq = sq^((fnisc-1)*divexact(n, fnisc))
      for s = 1:l
        nn = nq*wild_list[s][3]
        if nn > bound
          continue
        end
        push!(wild_list, (q*wild_list[s][1], wild_list[s][2], nn))
      end
    end
    # Only conductor exponents >= 2 require the wild bounds below.
    if tame
      continue
    end
    #=
      we have to use the conductor discriminant formula to understand the maximal possible exponent of q.
      Let ap be the exponent of p in the relative discriminant, let m be the conductor and h_(m,C) the cardinality of the
      quotient of ray class group by its subgroup C.
      Then
          ap= v_p(m)h_(m,C)- sum_{i=1:v_p(m)} h_(m/p^i, C)
      Since m is the conductor, h_(m/p^i, C)<= h_(m,C)/q.
      Consequently, we get
        v_p(m)<= (q*ap)/(h_(m,C)*(q-1))
    =#
    bound_max_exp = _wild_conductor_exponent_bound(n, expo, q, sq, lp[1][2], bound)

    for i=2:bound_max_exp
      d1=Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}()
      for j=1:length(lp)
        d1[lp[j][1]]=i
      end
      exp1 = i*(q-1)*divexact(n,q)
      nq= sq^(exp1)
      for s=1:l
        nn=nq*wild_list[s][3]
        if nn>bound
          continue
        end
        d2 = mergewith(max, d1, wild_list[s][2])
        if nisc!=1
          push!(wild_list, (q*wild_list[s][1], d2, nn))
        else
          push!(wild_list, (wild_list[s][1], d2, nn))
        end
      end
    end
  end

  #the final list
  final_list=Tuple{Int, Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}}[]
  for (el, nm) in list
    for (q,d,nm2) in wild_list
      if nm*nm2 > bound
        continue
      end
      push!(final_list, (el*q,d))
    end
  end
  reverse!(final_list)
  return final_list

end

###############################################################################
#
#  Conductors over QQ
#
###############################################################################

function squarefree_for_conductorsQQ(O::AbsSimpleNumFieldOrder, n::Int, a::Vector{Int}; coprime_to::Vector{ZZRingElem}=ZZRingElem[], unramified_outside::Vector{ZZRingElem} = ZZRingElem[])

  G = map(Int, snf(abelian_group(a))[1].snf)
  sqf= trues(n)
  primes= trues(n)
  deg = G[end]
  #remove primes that can be wildly ramified
  for x in coprime_to
    if x > n
      continue
    end
    el = Int(x)
    t=el
    while t <= n
      @inbounds sqf[t] = false
      @inbounds primes[t] = false
      t += el
    end
  end

  single = Vector{Int}()
  push!(single, 1)
  multiple = Vector{Int}()

  #sieving procedure
  #First, I can remove all the multiples of 2
  if !(2 in coprime_to)
    i=2
    while i<=length(sqf)
      @inbounds sqf[i] = false
      i+=2
    end
  end

  i=3
  b = isqrt(n)
  while i <= b
    if primes[i]
      if gcd(deg, i-1) == 1 || (!isempty(unramified_outside) && !(i in unramified_outside))
        @inbounds primes[i]=false
        @inbounds sqf[i]=false
        j=i
        while j<= n
         @inbounds primes[j]=false
         @inbounds sqf[j]=false
         j+=i
        end
      else
        j=i
        while j<= n
          @inbounds primes[j]=false
          j+=i
        end
        j=i^2
        t=2*j
        while j<= n
          @inbounds sqf[j]=false
          j+=t
        end
      end
    end
    i+=2
  end
  while i<=n
    if primes[i]
      if gcd(deg,i-1) == 1 || (!isempty(unramified_outside) && !(i in unramified_outside))
        @inbounds primes[i] = false
        @inbounds sqf[i]=false
        j = i
        while j <= n
         @inbounds sqf[j]=false
         j += i
        end
      end
    end
    i += 2
  end

  if length(G) > 1
    i = 3
    while i <= n
      if primes[i]
        push!(single, i)
      elseif sqf[i]
        push!(multiple, i)
      end
      i += 2
    end
  elseif !is_prime(deg)
    i = 3
    while i <= n
      if primes[i]
        if rem(i-1, deg) == 0
          push!(multiple, i)
        else
          push!(single, i)
        end
      elseif sqf[i]
        push!(multiple, i)
      end
      i += 2
    end
  else
    multiple = Int[i for i = 2:length(sqf) if sqf[i]]
  end

  return single, multiple

end



function conductors_tameQQ(O::AbsSimpleNumFieldOrder, a::Vector{Int}, bound::ZZRingElem; unramified_outside::Vector{ZZRingElem} = ZZRingElem[])

  #
  #  First, conductors coprime to the ramified primes and to the
  #  degree of the extension we are searching for.
  #
  n = prod(a)
  wild_ram = prime_divisors(ZZ(n))
  m = minimum(wild_ram)
  k = divexact(n, m)
  b1 = Int(iroot(ZZRingElem(bound),Int((m-1)*k)))

  return squarefree_for_conductorsQQ(O, b1, a, coprime_to = wild_ram, unramified_outside = unramified_outside)

end

function conductorsQQ(O::AbsSimpleNumFieldOrder, a::Vector{Int}, bound::ZZRingElem, tame::Bool=false; unramified_outside::Vector{ZZRingElem} = ZZRingElem[])

  K = nf(O)
  d = degree(O)
  n = prod(a)
  expo = a[end]
  wild_ram = prime_divisors(n)

  #
  # First, conductors for tamely ramified extensions
  #

  single, multiple = conductors_tameQQ(O, a, bound, unramified_outside = unramified_outside)

  #
  # Now include conductor factors at primes dividing the degree.
  #
  wild_list=Tuple{Int, Int, ZZRingElem}[(1, 1, 1)]
  for q in wild_ram
    if !isempty(unramified_outside) && !(q in unramified_outside)
      continue
    end
    l = length(wild_list)
    # Include tame exponent-one choices at q | n as well (Sircana,
    # Lemma 1.35 and the discussion before Lemma 1.36, cited above).
    nisc = gcd(q-1, n)
    if nisc != 1
      fnisc = minimum(prime_divisors(nisc))
      nq = ZZRingElem(q)^((fnisc-1)*divexact(n, fnisc))
      for s = 1:l
        nn = nq*wild_list[s][3]
        if nn > bound
          continue
        end
        push!(wild_list, (q*wild_list[s][1], wild_list[s][2], nn))
      end
    end
    if tame
      continue
    end
    #=
      we have to use the conductor discriminant formula to understand the maximal possible exponent of q.
      Let ap be the exponent of p in the relative discriminant, let m be the conductor and h_(m,C) the cardinality of the
      quotient of ray class group by its subgroup C.
      Then
          ap= v_p(m)h_(m,C)- sum_{i=1:v_p(m)} h_(m/p^i, C)
      Since m is the conductor, h_(m/p^i, C)<= h_(m,C)/q.
      Consequently, we get
        v_p(m)<= (q*ap)/(h_(m,C)*(q-1))
      To find ap, it is enough to compute a logarithm.
    =#
    v = valuation(expo, q)

    #I don't need to give a bound for a_p on the big extension but only on the maximum extension of q-power order
    #This is the only thing that matters for the exponent of the conductor
    nbound = q^v + v * q^v - 1
    boundsubext = iroot(bound, Int(divexact(n, q^v)))
    obound = flog(boundsubext, q)
    nnbound = valuation_bound_discriminant(n, q)
    bound_max_ap = min(nbound, obound, nnbound)  #bound on ap
    bound_max_exp = div(bound_max_ap, (q^(v-1))*(q-1)) #bound on the exponent in the conductor
    if q == 2
      bound_max_exp = min(bound_max_exp, valuation(expo, q)+2)
    else
      bound_max_exp = min(bound_max_exp, valuation(expo, q)+1)
    end
    t=(q-1)*divexact(n,q)
    for i=2:bound_max_exp
      nq= q^(i*t)
      for s=1:l
        nn=nq*wild_list[s][3]
        if nn>bound
          continue
        end
        push!(wild_list, (wild_list[s][1], wild_list[s][2]*q^i, nn))
      end
    end
  end

  #the final list
  final_list = Int[]
  exps = Int((minimum(wild_ram)-1)*divexact(n, minimum(wild_ram)))
  for el in multiple
    for (q,d,nm2) in wild_list
      if (ZZRingElem(el)^exps)*nm2 > bound
        continue
      end
      push!(final_list, (el*q*d))
    end
  end

  for el in single
    for j = 2:length(wild_list)
      q,d,nm2 = wild_list[j]
      if (ZZRingElem(el)^exps)*nm2 > bound
        continue
      end
      push!(final_list, (el*q*d))
    end
  end
  return final_list

end

################################################################################
#
#  Conductors generic
#
################################################################################



function conductors_generic(K::AbsSimpleNumField, gtype::Vector{Int}, absolute_bound::ZZRingElem; only_tame::Bool = false)
  return conductors_generic(lll(maximal_order(K)), gtype, absolute_bound; only_tame = only_tame)
end

function conductors_generic(OK::AbsSimpleNumFieldOrder, gtype::Vector{Int}, absolute_bound::ZZRingElem; only_tame::Bool = false)
  #I am assuming that gtype is in "SNF"
  # References below: C. Sircana, On the construction of number fields
  # with solvable Galois group (PhD thesis).
  # https://kluedo.ub.rptu.de/files/6407/Dissertation_Sircana.pdf
  # Lemma 1.16 (p. 5): conductor exponent one means tame ramification.
  # This includes primes above divisors of the group order.
  conds_tame = conductors_generic_tame(OK, gtype, absolute_bound)
  if only_tame
    return Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}[x[1] for x in conds_tame]
  end
  wild = prime_divisors(gtype[end])
  n = prod(gtype)
  # Relative discriminant norm bound: proof of Lemma 1.34 (p. 19).
  bound = div(absolute_bound, abs(discriminant(OK))^n)
  wild_primes = Vector{Tuple{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, UnitRange{Int}}}()
  @vprintln :AbExt 1 "Computing wild conductors ... "
  # Conductor exponent 1 is tame and was enumerated above.
  # The bounds below apply to wild ramification: conductor exponents >= 2.
  for p in wild
    lp = prime_decomposition(OK, p)
    for (P, v) in lp
      nP = norm(P)
      if nP > bound
        continue
      end
      vp = valuation(gtype[end], p)
      # Lemma 1.37 (p. 20) reduces to cyclic p-power subextensions.
      # A degree-p^vp quotient F/K attains this wild conductor:
      # maximal-order characters generate the p-primary character group.
      # Lemma 1.37 gives N(disc(F/K))^(n/p^vp) <= bound.
      boundsubext = iroot(bound, Int(divexact(n, p^vp)))
      # Lemma 1.39 (p. 21) bounds the local valuation by this logarithm.
      obound = flog(boundsubext, nP)

      # Proposition 1.40 (p. 21): for m=p^vp and ramification index e,
      # v_P(disc(F/K)) <= m/e*(e-1+e*v*vp) <= m-1+v*vp*m.
      # Here v=v_P(p); total ramification is not required.
      nbound = p^vp + v * vp * p^vp - 1

      bound_max_ap = min(nbound, obound)  #bound on ap
      # Lemma 1.38 (p. 20): phi(p^vp)*r <= v_P(disc(F/K)),
      # where r is the conductor exponent at P.
      ending_power = Int(div(bound_max_ap, (p-1)*p^(vp-1)))
      # This wild bound must not restrict tame exponent-one choices.
      if ending_power >= 2
        push!(wild_primes, (P, 2:ending_power))
      end
    end
  end
  #create now a sublist with just the wild ramified primes.
  conds_wild = Vector{Tuple{Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}, ZZRingElem}}()
  # Include extensions with no wild ramification.
  push!(conds_wild, (Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}(), ZZRingElem(1)))
  # For each p in wild_primes, p[2] describes the possible exponent
  # range. Of course, not every prime needs to appear, so we add
  # 0 to the list of possible exponents.
  it = cartesian_product_iterator(Array{Int}[push!(collect(x[2]), 0) for x in wild_primes], inplace = true)
  for I in it
    # The empty wild part was inserted above.
    if all(iszero, I)
      continue
    end
    D = Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}()
    nD = ZZRingElem(1)
    for j = 1:length(I)
      if iszero(I[j])
        continue
      end
      P = wild_primes[j][1]
      nP = norm(P, copy = false)
      p = minimum(P, copy = false)
      vp = minimum([valuation(gtype[i], p) for i = 1:length(gtype)])
      # Theorem 1.17 (p. 5) gives the wild lower bound I[j]*n*(p-1)/p.
      # For vp >= 1, the weight used here is a weaker lower bound.
      nD *= nP^((p^vp-p^(vp-1))*I[j])
      if nD > bound
        break
      end
      D[P] = I[j]
    end
    if nD > bound
      continue
    end
    push!(conds_wild, (D, nD))
  end
  @vprintln :AbExt 1 "... done"
  @vprintln :AbExt 1 "Merging tame and wild conductors ..."
  #Now, the final merge.
  conds = Vector{Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}}()
  for i in 1:length(conds_wild)
    for j in 1:length(conds_tame)
      if conds_wild[i][2]*conds_tame[j][2] <= bound
        # Local bounds multiply over distinct primes, as in Lemma 1.34.
        # A tame entry must not overwrite a wild power of the same prime.
        # Distinct prime ideals above the same rational prime may still mix.
        if any(P -> haskey(conds_wild[i][1], P), keys(conds_tame[j][1]))
          continue
        end
        push!(conds, merge(conds_wild[i][1], conds_tame[j][1]))
      end
    end
  end
  @vprintln :AbExt 1 "... done"
  return conds
end

function conductors_generic_tame(K::AbsSimpleNumField, gtype::Vector{Int}, absolute_bound::ZZRingElem)
  return conductors_generic_tame(lll(maximal_order(K), gtype, absolute_bound))
end

function conductors_generic_tame(OK::AbsSimpleNumFieldOrder, gtype::Vector{Int}, absolute_bound::ZZRingElem)
  n = prod(gtype)
  wild = prime_divisors(n)
  pmin = Int(minimum(wild))
  bound = div(absolute_bound, abs(discriminant(OK))^n)
  prime_bound = iroot(bound, pmin-1)
  @req fits(Int, prime_bound) "Discriminant bound too large: prime ideal norm bound must fit in Int"
  @vprintln :AbExt 1 "Tame conductors: Computing prime ideals ... "
  # Compare the tame norm bound in Sircana's thesis, Lemma 1.36 (p. 20).
  # The discriminant weight used below is at least pmin-1.
  # Thus N(P)^(pmin-1) <= bound is necessary.
  lp = prime_ideals_up_to(OK, Int(prime_bound))
  @vprintln :AbExt 1 "Tame conductors: found $(length(lp)) "
  lf = Vector{Tuple{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, ZZRingElem}}()
  dummy = Int[]
  for P in lp
    nP = norm(P)
    # Refine the tame gcd condition of Lemma 1.35 using the group exponent:
    # the ramification index divides both N(P)-1 and gtype[end].
    # This still applies when p divides the field degree.
    gn = gcd(nP-1, gtype[end])
    if isone(gn)
      continue
    end
    fgn = factor(gn)
    k = minimum(prime_divisors(gn))
    kp, cpk = ppio(gtype[end], Int(k))
    # Section 1.4.1, before Lemma 1.36: tame ramification of index t
    # gives discriminant exponent n*(1-1/t).
    # Since t >= k, the weaker weight n*(k-1)/kp is a lower bound too.
    dP = nP^(div(n, gtype[end])*(k-1)*cpk)
    if dP > bound
      continue
    end
    push!(lf, (P, dP))
  end
  #Now, I have to merge them.
  new_conds = Vector{Tuple{Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}, ZZRingElem}}()

  # All possible conductors are the squarefree products of the elements in lf with norm bounded
  # P1
  # P1, P2, P1*P2
  # P1, P2, P1*P2, P3, P3*P1, P3*P2, P3*P1*P2
  # ...
  # We iteratively construct all those products.
  # To be efficient, the list must always be ordered.
  # Thus we need an ordered list with
  # - in-order iteration
  # - fast random insertion
  # We use a tree to keep track of the indices for the ordering induced by the norm.
  # Our AVL implementation cannot handle ordering with are not anti-symmetric
  # (We keep track of the indicies, but compare them by comparing the corresponding norm.
  # This is not anti-symmetric).
  # To cicrumvent this, we keep an array of indices per norm.

  conds = Vector{Tuple{Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}, ZZRingElem}}()
  push!(conds, (Dict{AbsNumFieldOrderIdeal{AbsSimpleNumField, AbsSimpleNumFieldElem}, Int}(), ZZRingElem(1)))
  if isempty(lf)
    return conds
  end
  A = AVLTree{Tuple{Vector{Int}, ZZRingElem}}((i, j) -> i[2] < j[2], (i, j) -> i[2] == j[2])
  push!(A, ([1], ZZ(1)))
  @vprintln :AbExt 1 "Tame conductors: Computing all tame conductors ..."
  for i = 1:length(lf)
    empty!(new_conds)
    if i % 10000 == 1
      @vprintln :AbExt 1 "Tame conductors: ... $(length(lf) - i) left"
    end
    P = lf[i][1]
    dP = lf[i][2]
    for j in A
      Dd = dP*j[2]
      if Dd > bound
        break
      end
      for k in j[1]
        D = copy(conds[k][1])
        D[P] = 1
        push!(new_conds, (D, Dd))
      end
    end

    for j in 1:length(new_conds)
      newnorm = !haskey(A, (dummy, new_conds[j][2]))
      push!(conds, new_conds[j])
      if newnorm
        push!(A, ([length(conds)], new_conds[j][2]))
      else
        node = search_node(A, (dummy, new_conds[j][2]))
        @assert node.data[2] == new_conds[j][2]
        push!(node.data[1], length(conds))
      end
    end
  end
  @vprintln :AbExt 1 "Tame conductors: found $(length(conds))"
  sort!(conds, by = x -> x[2])
  return conds
end
