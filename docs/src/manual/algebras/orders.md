```@meta
CurrentModule = Hecke
CollapsedDocStrings = true
DocTestSetup = Hecke.doctestsetup()
```

# [Orders in associative algebras](@id associative-algebra-orders)

The following operations apply to `AssociativeAlgebraOrder`.

## Construction

Given a unital algebra `A` and a coefficient ring `R`, use
`Hecke.AssociativeAlgebraOrders.any_order(A, R)` to construct an order.
Apply `maximal_order` to the result to obtain a maximal overorder when
the maximal-order algorithms apply.

```@docs
Hecke.AssociativeAlgebraOrders.any_order(::Hecke.AbstractAssociativeAlgebra, ::Ring)
```

## Maps

`hom(O, C, [x1 => y1, x2 => y2, ...])` constructs an
`AssociativeAlgebraOrderMap`. Each source element must have parent `O`, and
each image must have exactly parent `C`. The source elements must generate
`O` over its coefficient ring. Module relations are always checked;
`check = false` skips only the identity and multiplication checks.
The codomain must support the coefficient-ring action.

Evaluate with `f(x)`. The coefficient map is available as `ring_map(f)`.
Element preimages, kernels, and map predicates are available when supported
by the module backend. For an order codomain,
`image(f)` returns the coefficient lattice of the image; it can have smaller
rank than the codomain. For a quotient projection, it returns the quotient
algebra.

For maps between orders, `image(f, L)` transports a coefficient lattice
contained in the source order. `preimage(f, L)` returns the coefficient
lattice of source elements mapping into `L`, even if `L` extends outside
the target order. Both use the ambient algebra and coefficient ring of
the corresponding endpoint.

Use `image(f, I)` for exact ideal images under maps between orders and
residue projections. For a map between orders, the image must be stable
under the target order on the same sides as `I`. When stability fails,
`image(f, coefficient_lattice(I))` still gives the lattice image.

```@docs
Hecke.hom(::Hecke.AssociativeAlgebraOrder, ::NCRing, ::Vector{<:Pair})
Hecke.image(::Hecke.AssociativeAlgebraOrderMap, ::Hecke.AssociativeAlgebraLattice)
Hecke.preimage(::Hecke.AssociativeAlgebraOrderMap, ::Hecke.AssociativeAlgebraLattice)
Hecke.image(::Hecke.AssociativeAlgebraOrderMap, ::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderIdeal)
Hecke.preimage(::Hecke.AssociativeAlgebraOrderMap, ::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderIdeal)
```

## Quotients

For an integral two-sided ideal `I` of `O`, `quo(O, I)` returns the
quotient ring and its projection. The additive quotient can have torsion.
Use `preimage(f, x)` for a representative of a quotient element in `O`.
When `O/I` is torsion-free over the coefficient ring, `quotient_order(O, I)`
represents it as an order in the quotient ambient algebra and returns the
order projection.

```@docs
Hecke.quo(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraOrderIdeal)
Hecke.quotient_order(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraOrderIdeal)
```

### Residue algebras

For a two-sided ideal `I` of `O` with `p*O` contained in `I`,
`quo(O, I, p)` returns the algebra `O/I` over the residue field at `p`
and its projection. Use `quo(O, p)` for `O/pO`. Over a PID, `p` is a prime
element; over a supported maximal Dedekind coefficient ring, it is a
nonzero prime ideal. This includes finite and infinite function-field orders.

The projection preserves products and the identity. Its `ring_map` is the
coefficient-ring reduction. Element preimages are chosen representatives in
`O`, and the preimage of a two-sided ideal of the quotient is an integral
two-sided ideal of `O`.

```@docs
Hecke.quo(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderIdeal, ::Any)
Hecke.preimage(::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderMap, ::Hecke.AbsAlgAssIdl)
```

## Local maximal orders

For a prime `p` of the coefficient ring, `pradical(O, p)` returns the
preimage of the Jacobson radical of `O/pO`. `prime_ideals_over(O, p)`
returns all maximal two-sided ideals containing `pO`. Both return ideals
of exactly `O` and support the same PID and maximal Dedekind coefficient
rings as residue-algebra quotients, including function-field orders.

For a separable ambient algebra, `phereditary_overorder(O, p)` returns a
locally hereditary overorder, and `pmaximal_overorder(O, p)` returns a
locally maximal overorder. Both preserve the localizations away from `p`.
Use `is_maximal(O, p)` to test local maximality; this does not certify
global maximality. The residue-field radical and semisimple decomposition
must be supported by the corresponding algebra algorithms.

```@docs
Hecke.pradical(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.prime_ideals_over(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.phereditary_overorder(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.pmaximal_overorder(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.is_maximal(::Hecke.AssociativeAlgebraOrder, ::Any)
```

## Global maximal orders

`maximal_order(O)` returns a maximal overorder in the same algebra over the
same coefficient ring. Its result is cached on `O`; `cached = false`
recomputes it. `is_maximal(O)` certifies global maximality, with
`is_known(is_maximal, O)` reporting whether that result is cached. Local
maximality at a single prime does not set this global status.

The ambient algebra must be separable. Reduced traces, discriminant
factorization, and the local maximal-order algorithms must be supported.
This includes polynomial and infinity-localized PIDs and maximal Dedekind
orders in number fields and function fields.

`discriminant(O)` is a coefficient-ring element over a PID and an integral
coefficient ideal over a maximal Dedekind ring. Its zero-dimensional value
is one.

```@docs
Hecke.discriminant(::Hecke.AssociativeAlgebraOrder)
Hecke.maximal_order(::Hecke.AssociativeAlgebraOrder)
Hecke.is_maximal(::Hecke.AssociativeAlgebraOrder)
```

## Ideal operations

The reduced-trace dual is a two-sided lattice and may be fractional.
`denominator_ideal(L, O)` gives the coefficient scalars taking `L` into
`O`. Exact division also returns a coefficient lattice, with
`divexact_left(I, J)` solving `J*Q = I` and `divexact_right(I, J)` solving
`Q*J = I` as coefficient lattices.

`normred(I)` gives a coefficient ideal for an ideal of a maximal order in
a central simple algebra. `normred_over_center(I)` takes a full ideal of a
maximal order in a separable algebra and gives an ideal of the center order.
The ordinary `norm(I)` measures the coefficient index.

Use `maximal_integral_ideals(O, p; side)` for maximal left or right ideals
above a coefficient prime. The two-sided prime ideals above `p` are given
by `prime_ideals_over(O, p)`. For a full integral ideal in a commutative
separable algebra, `primary_decomposition(I)` returns the primary factors
paired with their associated primes. If the order is maximal, `factor(I)`
returns the prime ideals and their exponents.

```@docs
Hecke.trace_dual(::Hecke.AssociativeAlgebraOrder)
Hecke.denominator_ideal(::Hecke.AssociativeAlgebraLattice, ::Hecke.AssociativeAlgebraOrder)
Hecke.divexact_left(::Hecke.AssociativeAlgebraLattice, ::Hecke.AssociativeAlgebraLattice)
Hecke.divexact_right(::Hecke.AssociativeAlgebraLattice, ::Hecke.AssociativeAlgebraLattice)
Hecke.normred(::Hecke.AssociativeAlgebraOrderIdeal)
Hecke.normred_over_center(::Hecke.AssociativeAlgebraOrderIdeal)
Hecke.maximal_integral_ideals(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.maximal_integral_ideal(::Hecke.AssociativeAlgebraOrder, ::Any)
Hecke.maximal_integral_ideal_containing(::Hecke.AssociativeAlgebraOrderIdeal, ::Any, ::Symbol)
Hecke.primary_decomposition(::Hecke.AssociativeAlgebraOrderIdeal, ::Hecke.AssociativeAlgebraOrder)
Hecke.factor(::Hecke.AssociativeAlgebraOrderIdeal)
```
