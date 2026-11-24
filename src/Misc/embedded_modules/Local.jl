function _check_coefficient_prime(M::EmbeddedModule{_PID}, p)
  R = ring(M)
  p = _pid_prime_generator(p)
  p isa Integer && (p = R(p))
  @req p isa RingElem && parent(p) === R "Prime must belong to the coefficient ring"
  if R isa ZZRing
    p = abs(p)
    @req is_prime(p) "Element must be prime"
  else
    @req Hecke.is_irreducible(p) "Element must be prime"
  end
  return p
end

function _check_coefficient_prime(M::EmbeddedModule{_DD}, p)
  R = ring(M)
  @req Hecke.is_maximal(R) "The coefficient ring must be a maximal order"
  @req overring(M) === Hecke.field(R) "The overring must be the fraction field"
  @req p isa Union{Hecke.NumFieldOrderIdeal, Hecke.GenOrdIdl} "Prime must be an integral coefficient ideal"
  @req Hecke.order(p) === R "Prime ideal must belong to the coefficient ring"
  @req !iszero(p) && is_prime(p) "Ideal must be nonzero and prime"
  return p
end

_scale_coefficient_prime_power(M::EmbeddedModule{_PID}, p, e) =
  image(fraction_map(M), _pid_prime_generator(p))^e*M

_scale_coefficient_prime_power(M::EmbeddedModule{_DD}, p, e) =
  Hecke.fractional_ideal(p)^e*M

@doc raw"""
    is_subset_locally(M::EmbeddedModule, N::EmbeddedModule, p)

Return whether `M` localized at `p` is contained in `N` localized at `p`.
Require compatible modules over a PID or a maximal Dedekind order. Use a
nonzero prime ideal, or a prime element over a PID.
"""
function is_subset_locally(M::EmbeddedModule, N::EmbeddedModule, p)
  _check_compatible(M, N)
  p = _check_coefficient_prime(M, p)
  H = intersect(M, N)
  rank(H) == rank(M) || return false
  return iszero(_coefficient_valuation(M, module_index(H, M), p))
end

@doc raw"""
    is_equal_locally(M::EmbeddedModule, N::EmbeddedModule, p)

Return whether `M` and `N` have equal localizations at `p`, with the same
coefficient-ring and prime conventions as `is_subset_locally`.
"""
function is_equal_locally(M::EmbeddedModule, N::EmbeddedModule, p)
  _check_compatible(M, N)
  p = _check_coefficient_prime(M, p)
  rank(M) == rank(N) || return false
  H = intersect(M, N)
  rank(H) == rank(M) || return false
  return iszero(_coefficient_valuation(M, module_index(H, M), p)) &&
         iszero(_coefficient_valuation(N, module_index(H, N), p))
end

@doc raw"""
    lattice_with_local_conditions(M::EmbeddedModule, primes, modules)

Return the unique module whose localization at each `primes[i]` equals
that of `modules[i]` and whose other localizations equal those of `M`.
Require compatible modules with the same fraction-field span and distinct
primes, using the prime conventions of `is_subset_locally`.
"""
function lattice_with_local_conditions(M::EmbeddedModule, primes,
                                        modules::AbstractVector)
  @req length(primes) == length(modules) "Numbers of primes and modules must agree"
  ps = [_check_coefficient_prime(M, p) for p in primes]
  ideals = [_coefficient_prime_power(M, p, 1) for p in ps]
  @req length(unique(ideals)) == length(ideals) "Primes must be distinct"
  L = M
  for (p, N) in zip(ps, modules)
    _check_compatible(M, N)
    H = intersect(L, N)
    @req rank(H) == rank(L) == rank(N) "Modules must have the same fraction-field span"
    # A finite-length module over a DVR is annihilated by p^length.
    # Thus N_p lies in V_p for V = p^(-e)*L, while V_q = L_q away
    # from p. For W = N intersect V, W + p^k*V has exactly the desired
    # localizations. This is the local patching used by the legacy
    # lattice_with_local_conditions, without factoring global denominators.
    e = _coefficient_valuation(N, module_index(H, N), p)
    V = _scale_coefficient_prime_power(L, p, -e)
    W = intersect(N, V)
    k = _coefficient_valuation(V, module_index(W, V), p)
    L = W + _scale_coefficient_prime_power(V, p, k)
  end
  return L
end
