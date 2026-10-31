@doc raw"""
    mod(x::AssociativeAlgebraLatticeElem, N::AssociativeAlgebraLattice)

Return the representative of `x + N` obtained by normal-form reduction in the
underlying embedded modules. Require `N` to be compatible with and contained
in `parent(x)`. The result has the same parent as `x`.
"""
function mod(x::AssociativeAlgebraLatticeElem, N::AssociativeAlgebraLattice)
  _check_compatible(parent(x), N)
  m = mod(elem_in_module(x), underlying_module(N))
  return AssociativeAlgebraLatticeElem(parent(x), m)
end

@doc raw"""
    quo(L::AssociativeAlgebraLattice, N::AssociativeAlgebraLattice)

For supported PID or Dedekind coefficients and compatible lattices with `N`
contained in `L`, return `(Q, f)` representing the module quotient `L/N` and
its projection as provided by the embedded-module backend. The quotient
may have torsion. The map accepts elements of `L`; its preimages are elements
of `L`, and its kernel is a lattice in the ambient object of `L`. The quotient
has its coefficient-module structure; no order action is attached.
"""
function quo(L::AssociativeAlgebraLattice, N::AssociativeAlgebraLattice)
  _check_compatible(L, N)
  Q, f = quo(underlying_module(L), underlying_module(N))
  return Q, AssociativeAlgebraLatticeMap(L, Q, f; check = false)
end

function quotient_vector_space(L::AssociativeAlgebraLattice,
                               p::Union{RingElem, NumFieldOrderIdeal, GenOrdIdl})
  V, f = quotient_vector_space(underlying_module(L), p)
  return V, AssociativeAlgebraLatticeMap(L, V, f; check = false)
end

function quotient_vector_space(L::AssociativeAlgebraLattice, N::AssociativeAlgebraLattice,
                               p::Union{RingElem, NumFieldOrderIdeal, GenOrdIdl})
  _check_compatible(L, N)
  V, f = quotient_vector_space(underlying_module(L), underlying_module(N), p)
  return V, AssociativeAlgebraLatticeMap(L, V, f; check = false)
end
