# Ideals for principal ideal domains
struct PIDIdeal{T} <: Ideal{T}
  gen::T

  PIDIdeal(x::T) where {T} = new{T}(_canonicalize(x))
end

base_ring(x::PIDIdeal) = parent(x.gen)

order(x::PIDIdeal) = base_ring(x)

base_ring_type(::Type{PIDIdeal{T}}) where {T} = parent_type(T)

_can_canonicalize(::Type{ZZRingElem}) = true

_can_canonicalize(::Type{<:PolyRingElem{T}}) where {T <: FieldElem} = true

_can_canonicalize(::Type{<:FieldElem}) = true

_can_canonicalize(::Type{<:KInftyElem}) = true

function _canonicalize(x::ZZRingElem)
  if x > 0
    return x
  else
    return abs(x)
  end
end

function _canonicalize(x::PolyRingElem{ <: FieldElem})
  if is_monic(x)
    return x
  else
    return iszero(x) ? x : inv(canonical_unit(x)) * x
  end
end

_canonicalize(x::FieldElem) = iszero(x) ? x : one(x)

_canonicalize(x::KInftyElem) = iszero(x) ? x : divexact(x, canonical_unit(x))

_canonicalize(x) = x

Base.hash(x::PIDIdeal{T}, h::UInt) where {T} = _can_canonicalize(T) ? hash(gen(x), h) : zero(UInt)

# constructors
function _ideal_pid(R::Ring, x::RingElement, y::RingElement...)
  return PIDIdeal(mapreduce(z -> parent(z) === R ? z : R(z), gcd, (x,y...)))
end

function _ideal_pid(R::Ring, x::Vector)
  return _ideal_pid(R, mapreduce(x -> parent(x) === R ? x : R(x), gcd, x; init = zero(R)))
end

function ideal(R::PolyRing{<:FieldElem}, x::RingElement, y::RingElement...)
  return _ideal_pid(R, x, y...)
end

function ideal(R::PolyRing{<:FieldElem}, xs::Vector)
  return _ideal_pid(R, xs)
end

function ideal(R::KInftyRing, x::RingElement, y::RingElement...)
  return _ideal_pid(R, x, y...)
end

function ideal(R::KInftyRing, xs::Vector)
  return _ideal_pid(R, xs)
end

function ideal(R::Field, x::RingElement, y::RingElement...)
  return _ideal_pid(R, x, y...)
end

function ideal(R::Field, xs::AbstractVector{T}) where T<:RingElement
  return _ideal_pid(R, xs)
end

ideal_type(::Type{T}) where {T<:Field} = PIDIdeal{elem_type(T)}

ideal_type(::Type{T}) where {T<:PolyRing{<:FieldElem}} = PIDIdeal{elem_type(T)}

ideal_type(::Type{T}) where {T<:KInftyRing} = PIDIdeal{elem_type(T)}


# Show

function Base.show(io::IO, x::PIDIdeal)
  print(io, "ideal(", gen(x), ")")
end

# comparison
function ==(I::PIDIdeal{T}, J::PIDIdeal{T}) where {T}
  if _can_canonicalize(T)
    return I.gen == J.gen
  else
    return divides(I.gen, J.gen) && divides(J.gen, I.gen)
  end
end

# access
gen(I::PIDIdeal) = I.gen

gens(I::PIDIdeal{T}) where {T} = T[I.gen]

# arithmetic

function *(s::RingElement, J::PIDIdeal)
  t = s * J.gen
  return ideal(parent(t), s * J.gen)
end

function *(J::PIDIdeal, s::RingElement)
  return s*J
end

# Arithmetic

gcd(x::PIDIdeal, y::PIDIdeal) = PIDIdeal(gcd(x.gen, y.gen))

lcm(x::PIDIdeal, y::PIDIdeal) = intersect(x, y)

+(x::PIDIdeal, y::PIDIdeal) = gcd(x, y)

*(x::PIDIdeal, y::PIDIdeal) = PIDIdeal(x.gen * y.gen)

^(x::PIDIdeal, n::Integer) = PIDIdeal(x.gen ^ n)

^(x::PIDIdeal, n::ZZRingElem) = PIDIdeal(x.gen ^ n)

intersect(x::PIDIdeal, y::PIDIdeal) = PIDIdeal(lcm(x.gen, y.gen))

@doc raw"""
    idempotents(I::PIDIdeal, J::PIDIdeal)

Return `e in I` and `f in J` with `e + f == 1`. Require coprime ideals
of the same ring.
"""
function idempotents(I::PIDIdeal, J::PIDIdeal)
  @req base_ring(I) === base_ring(J) "Ideals must belong to the same ring"
  a, b = gen(I), gen(J)
  d, _, v = gcdx(a, b)
  @req is_unit(d) "Ideals must be coprime"
  f = divexact(v*b, d)
  return one(f) - f, f
end

@doc raw"""
    factor(I::PIDIdeal)

Return the prime ideal factorization of the nonzero ideal `I` as a
dictionary of prime ideals and their exponents.
"""
function factor(I::PIDIdeal)
  @req !is_zero(I) "The ideal must be nonzero"
  result = Dict{typeof(I), Int}()
  is_one(I) && return result
  for (p, e) in factor(gen(I))
    result[PIDIdeal(p)] = e
  end
  return result
end

@doc raw"""
    root(I::PIDIdeal, n::Int)

Return the exact `n`-th root of `I` in the same coefficient ring. Require
`n > 0` and throw an `ArgumentError` if the root does not exist.
"""
root(I::PIDIdeal, n::Int) = _root_from_ideal_factorization(I, n)

function _root_from_ideal_factorization(I, n::Int)
  @req n > 0 "The root degree must be positive"
  (n == 1 || iszero(I) || isone(I)) && return I
  J = I^0
  for (P, e) in factor(I)
    q, r = divrem(e, n)
    @req iszero(r) "The ideal has no exact $n-th root"
    J *= P^q
  end
  return J
end

# Predicates

function is_one(x::PIDIdeal{T}) where {T}
  if _can_canonicalize(T)
    return is_one(gen(x))
  else
    return is_unit(gen(x))
  end
end

is_zero(x::PIDIdeal) = is_zero(gen(x))

is_maximal(I::PIDIdeal{<:PolyRingElem{<:FieldElem}}) = is_irreducible(gen(I))

is_maximal(I::PIDIdeal{<:FieldElem}) = is_zero(I)

is_prime(I::PIDIdeal) = is_zero(I) || is_maximal(I)

is_prime(I::PIDIdeal{<:FieldElem}) = is_zero(I)

radical(I::PIDIdeal{<:FieldElem}) = I

#is_primary(I::PIDIdeal) = is_zero(I) || is_prime_power_with_data(gen(I))[1]

#radical(I::PIDIdeal) = iszero(I) ? I : ideal(radical(gen(I)))

#primary_decomposition(I::PIDIdeal) = iszero(I) ? [ (I,I) ] :
#  [ (ideal(p^k), ideal(p)) for (p,k) in factor(gen(I)) ]
