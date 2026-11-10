@doc raw"""
    phereditary_overorder(O::AssociativeAlgebraOrder, p;
                         return_pradical = Val(false))

Return an order containing `O` whose localization at `p` is hereditary,
with the same localizations as `O` away from `p`. Require the ambient
algebra to be separable. Use a prime element over a PID or a nonzero
prime ideal over a supported maximal Dedekind coefficient ring, with
residue algebra supported by `radical`.

With `return_pradical = Val(true)`, return `(S, J)`, where `S` is the
resulting order and `J` is its `p`-radical, as an ideal of exactly `S`.
Return `O` itself if its localization is already hereditary.
"""
function phereditary_overorder(O::AssociativeAlgebraOrder, p;
                               return_pradical::Val{with_radical} =
                                 Val(false)) where {with_radical}
  _check_maximal_order_algebra(algebra(O))
  J = pradical(O, p)
  # Friedrichs, Berechnung von Maximalordnungen ueber Dedekindringen,
  # Algorithm 4.12: radical idealizers reach a hereditary order.
  while true
    S = left_order(J)
    if S == O
      return with_radical ? (O, J) : O
    end
    O = S
    J = pradical(O, p)
  end
end

@doc raw"""
    pmaximal_overorder(O::AssociativeAlgebraOrder, p)

Return an order containing `O` whose localization at `p` is maximal,
with the same localizations as `O` away from `p`. Require the ambient
algebra to be separable.
"""
function pmaximal_overorder(O::AssociativeAlgebraOrder, p)
  # Friedrichs (2000), Algorithms 4.12 and 4.17, as in AlgAssRelOrd/Order.jl:
  # https://www.kantmath.de/publications/diss/diss_fried.pdf
  # A stable radical idealizer only proves heredity. Test the prime-ideal
  # idealizers as well, restarting after each strict enlargement.
  while true
    O, J = phereditary_overorder(O, p; return_pradical = Val(true))
    enlarged = false
    for P in _prime_ideals_over(O, J, p; strict_containment = true)
      S = left_order(P)
      if S != O
        O = S
        enlarged = true
        break
      end
    end
    enlarged || return O
  end
end

@doc raw"""
    is_maximal(O::AssociativeAlgebraOrder, p) -> Bool

Return whether the localization of `O` at `p` is a maximal order.
Require the hypotheses of `pmaximal_overorder`. This tests maximality
only at the specified prime.
"""
function is_maximal(O::AssociativeAlgebraOrder, p)
  return pmaximal_overorder(O, p) == O
end

function _check_maximal_order_algebra(A::AbstractAssociativeAlgebra)
  # A unital algebra of dimension at most one is separable. In higher
  # dimensions, separability of a semisimple algebra is that of its center;
  # see Voight, Quaternion Algebras (2021), Definition 7.9.1 and
  # Theorem 7.9.4: https://doi.org/10.1007/978-3-030-56694-4_7
  dim(A) <= 1 && return nothing
  Z, _ = center(A)
  # The trace criterion for the commutative center works over imperfect
  # fields as well. Reuse known simplicity before asking for the radical.
  @req dim(Z) == 1 || !iszero(det(trace_matrix(Z))) "The center must be separable"
  dim(Z) == dim(A) && return nothing
  @req (is_simple_known(A) && is_simple(A)) || is_semisimple(A) "The ambient algebra must be semisimple"
  return nothing
end

is_maximal_known(O::AssociativeAlgebraOrder) = is_known(is_maximal, O)
is_known(::typeof(is_maximal), O::AssociativeAlgebraOrder) =
  has_attribute(O, :is_maximal)

@doc raw"""
    maximal_order(O::AssociativeAlgebraOrder; cached = true)

Return a maximal order containing `O`, with the same ambient algebra and
coefficient ring.
"""
function maximal_order(O::AssociativeAlgebraOrder; cached::Bool = true)
  if cached && has_attribute(O, :maximal_order)
    return get_attribute(O, :maximal_order)::typeof(O)
  end
  _check_maximal_order_algebra(algebra(O))
  # Friedrichs (2000), Algorithm 3.18. Local enlargements preserve all
  # other localizations, and overorders cannot introduce new index primes.
  primes = EmbeddedModules._maximality_primes(underlying_module(O),
                                             discriminant(O))
  S = O
  for p in primes
    S = pmaximal_overorder(S, p)
  end
  set_attribute!(S, :is_maximal, true)
  set_attribute!(S, :maximal_order, S)
  set_attribute!(O, :is_maximal, S == O)
  cached && set_attribute!(O, :maximal_order, S)
  return S::typeof(O)
end

@doc raw"""
    is_maximal(O::AssociativeAlgebraOrder) -> Bool

Return whether `O` is a maximal order in its ambient algebra over its
coefficient ring.
"""
function is_maximal(O::AssociativeAlgebraOrder)
  if is_known(is_maximal, O)
    return get_attribute(O, :is_maximal)::Bool
  end
  _check_maximal_order_algebra(algebra(O))
  primes = EmbeddedModules._maximality_primes(underlying_module(O),
                                             discriminant(O))
  for p in primes
    if pmaximal_overorder(O, p) != O
      # A local enlargement disproves global maximality, but it need not
      # be a globally maximal overorder, so do not cache it as one.
      set_attribute!(O, :is_maximal, false)
      return false
    end
  end
  set_attribute!(O, :is_maximal, true)
  set_attribute!(O, :maximal_order, O)
  return true
end
