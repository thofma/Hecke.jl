@attr order_type(typeof(L)) function left_order(L::AssociativeAlgebraLattice{S, A}) where {S, A <: AbstractAssociativeAlgebra}
  M = _left_order_module(L)
  return order(lattice(algebra(L), coefficient_ring(L), M); check = false)
end

@attr order_type(typeof(L)) function right_order(L::AssociativeAlgebraLattice{S, A}) where {S, A <: AbstractAssociativeAlgebra}
  M = _right_order_module(L)
  return order(lattice(algebra(L), coefficient_ring(L), M); check = false)
end

@doc raw"""
    conductor(O::AssociativeAlgebraOrder, S::AssociativeAlgebraOrder;
              side = :left)
    conductor(O::AssociativeAlgebraOrder, S::AssociativeAlgebraOrder, side)

For orders `O` contained in `S`, return the conductor
`{x in O | S*x is contained in O}` for `side = :left`, or
`{x in O | x*S is contained in O}` for `side = :right`.
Both results are returned as two-sided ideals of `O`.
For `side = :twosided`, return the largest two-sided ideal of `S` contained
in `O`, given by `{x in O | S*x*S is contained in O}`, as an ideal of `S`.
The orders must have the same ambient algebra and coefficient ring.

"""
function conductor(O::AssociativeAlgebraOrder, S::AssociativeAlgebraOrder;
                   side::Symbol = :left)
  @req side in (:left, :right, :twosided) "The side must be :left, :right, or :twosided"
  @req is_compatible(O, S) "The orders have different ambient algebras or coefficient rings"
  @req issubset(O, S) "The first order must be contained in the second"
  LS = underlying_lattice(S)
  action = side === :right ? :left : :right
  # Since S contains the identity, the first colon already lies in O.
  L = colon(underlying_lattice(O), LS; side = action)
  if side === :twosided
    # Require x*S to lie in the left conductor, so S*x*S lies in O.
    L = colon(L, LS; side = :left)
    return AssociativeAlgebraOrderIdeal(S, underlying_module(L);
                                        side = :twosided, check = false)
  end
  return ideal(O, L; side = :twosided, check = false)
end

conductor(O::AssociativeAlgebraOrder, S::AssociativeAlgebraOrder,
          side::Symbol) = conductor(O, S; side)

@doc raw"""
    central_conductor(O::AssociativeAlgebraOrder, S::AssociativeAlgebraOrder)

For orders `O` contained in `S`, return the central conductor as an integral
two-sided ideal of `center(S)[1]`. If `(Z, iota) = center(S)`, it consists
of the elements `z` of `algebra(Z)` with `iota(z)*S` contained in `O`.
The orders must have the same ambient algebra and coefficient ring.
Support PID and maximal Dedekind coefficient rings.
"""
function central_conductor(O::AssociativeAlgebraOrder,
                           S::AssociativeAlgebraOrder)
  I = conductor(O, S)
  Z, iota = center(S)
  # Central elements satisfy both one-sided conductor conditions. Pull back
  # one conductor; z*c*S lies in z*S for c in Z(S), giving an ideal of Z(S).
  L = preimage(iota, coefficient_lattice(I))
  return twosided_ideal(Z, L; check = false)
end
