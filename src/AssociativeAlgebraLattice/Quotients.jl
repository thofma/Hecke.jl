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
    _small_lift(x::AssociativeAlgebraLatticeElem, I, L::AssociativeAlgebraLattice)

Return a representative of `x + I*parent(x)` by reducing the coordinates
of the products of `x` with coefficient generators of `L`. Require `I` to
be an ideal of the common coefficient ring and `L` to be full in the
common unital ambient algebra.
"""
function _small_lift(x::AssociativeAlgebraLatticeElem, I,
                     L::AssociativeAlgebraLattice)
  D = parent(x)
  _check_compatible(coefficient_lattice(D), coefficient_lattice(L))
  A = ambient_space(L)
  @req A isa AbstractAssociativeAlgebra && has_one(A) "Require a unital algebra"
  @req is_full_lattice(L) "The lattice must have full rank"
  T = hcat((representation_matrix(A(ambient_coordinates(g)), :right)
            for g in gens(underlying_module(L)))...)
  y = EmbeddedModules._small_lift(elem_in_module(x), I*underlying_module(D), T)
  return AssociativeAlgebraLatticeElem(D, y)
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

function quotient_vector_space(L::AssociativeAlgebraLattice, p)
  V, f = quotient_vector_space(underlying_module(L), p)
  return V, AssociativeAlgebraLatticeMap(L, V, f; check = false)
end

function quotient_vector_space(L::AssociativeAlgebraLattice, N::AssociativeAlgebraLattice,
                               p::Union{RingElem, NumFieldOrderIdeal, GenOrdIdl})
  _check_compatible(L, N)
  V, f = quotient_vector_space(underlying_module(L), underlying_module(N), p)
  return V, AssociativeAlgebraLatticeMap(L, V, f; check = false)
end

@doc raw"""
    quotient_vector_space(m::AssociativeAlgebraLatticeMap, p)

For a lattice map `m: L -> N` and a prime `p` of the common coefficient
ring, return `(f, qL, qN)`, where `qL` and `qN` are the projections onto
`L/pL` and `N/pN`. The induced map `f` is linear over the residue field at
`p` and satisfies `f(qL(x)) == qN(m(x))` for every `x` in `L`.
"""
function quotient_vector_space(
    m::AssociativeAlgebraLatticeMap{<:AssociativeAlgebraLattice,
                                  <:AssociativeAlgebraLattice}, p)
  W, qN = quotient_vector_space(codomain(m), p)
  V, qL = quotient_vector_space(domain(m), ring_map(qN))
  images = elem_type(W)[qN(m(preimage(qL, b))) for b in basis(V)]
  return hom(V, W, images), qL, qN
end
