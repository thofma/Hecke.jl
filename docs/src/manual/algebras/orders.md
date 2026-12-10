```@meta
CurrentModule = Hecke
CollapsedDocStrings = true
DocTestSetup = Hecke.doctestsetup()
```

# [Orders in associative algebras](@id associative-algebra-orders)

!!! warning "Experimental API"
    The entire associative algebra order interface described here is
    experimental, including the lattice and ideal operations. Function
    signatures, return types, and behavior may change in future releases.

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

For a finite quotient ring `Q`, `unit_group_generators(Q)` returns generators
of its unit group, and `K1_generators(Q)` returns units representing
generators of its algebraic $K_1$. Both return elements of `Q`.

```@docs
Hecke.unit_group_generators(::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderQuotient)
Hecke.K1_generators(::Hecke.AssociativeAlgebraOrders.AssociativeAlgebraOrderQuotient)
```

### Residue algebras

For a two-sided ideal `I` of `O` with `p*O` contained in `I`,
`quo(O, I, p)` returns the algebra `O/I` over the residue field at `p`
and its projection. Use `quo(O, p)` for `O/pO`. Pass a nonzero prime ideal
of the coefficient ring, or a prime element over a PID. This includes
finite and infinite function-field orders.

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

## Local lattices and generators

Local containment, equality, and gluing are available for coefficient
lattices, lattices with a distinguished order action, and integral ideals.
`lattice_with_local_conditions(L, primes, lattices)` uses `L` as the
reference at every prime outside the list. Input lattices must have the
same fraction-field span and compatible order actions. The result retains
that action; gluing integral ideals returns an integral ideal whenever the
result is stable on at least one side. A common left or right action of all
inputs guarantees this.

```@docs
Hecke.is_subset_locally(::Hecke.AssociativeAlgebraLattice, ::Hecke.AssociativeAlgebraLattice, ::Any)
Hecke.is_equal_locally(::Hecke.AssociativeAlgebraLattice, ::Hecke.AssociativeAlgebraLattice, ::Any)
Hecke.lattice_with_local_conditions(::Hecke.AssociativeAlgebraLattice, ::Any, ::AbstractVector)
Hecke.is_subset_locally(::Hecke.AssociativeAlgebraOrderIdeal, ::Hecke.AssociativeAlgebraOrderIdeal, ::Any)
Hecke.is_equal_locally(::Hecke.AssociativeAlgebraOrderIdeal, ::Hecke.AssociativeAlgebraOrderIdeal, ::Any)
Hecke.lattice_with_local_conditions(::Hecke.AssociativeAlgebraOrderIdeal, ::Any, ::AbstractVector)
```

`is_locally_free(L, p; side)` tests rank-one freeness over the distinguished
order and returns a Boolean. `is_locally_free_with_data(L, p; side)` returns
a flag and an ambient algebra generator. Use `:right` for `L_p = x*O_p` and
`:left` for `L_p = O_p*x`. Both accept fractional algebra lattices and full
integral ideals. `locally_free_basis` returns a generator or throws when the
lattice is not locally free.

For ideals, `is_locally_principal(I, p; side)` returns a Boolean.
Use `is_locally_principal_with_data(I, p; side)` to also obtain a local
generator. Both support zero ideals and ideals of smaller rank. For full
ideals, local principality is equivalent to rank-one local freeness on the
same side.

For full right lattices in the same algebra module,
`is_locally_isomorphic_with_isomorphism(L, M, p)` returns a flag and an
ambient module map. On success its image of `L` equals `M` locally at `p`.
`endomorphism_ring(L)` constructs the order of ambient module
endomorphisms preserving `L`.

```@docs
Hecke.is_locally_free(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraLattice, ::Any)
Hecke.is_locally_free_with_data(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraLattice, ::Any)
Hecke.is_locally_principal(::Hecke.AssociativeAlgebraOrderIdeal, ::Any)
Hecke.is_locally_principal_with_data(::Hecke.AssociativeAlgebraOrderIdeal, ::Any)
Hecke.locally_free_basis(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraLattice, ::Any)
Hecke.image(::Hecke.ModAlgHom, ::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss})
Hecke.endomorphism_ring(::Hecke.EndAlgMap, ::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss})
Hecke.is_locally_isomorphic_with_isomorphism(::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss}, ::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss}, ::Any)
Hecke.is_locally_isomorphic(::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss}, ::Hecke.AssociativeAlgebraLattice{<:Any, <:Hecke.ModAlgAss}, ::Any)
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

## Ray class groups of maximal étale orders

`ray_class_group(g)` computes the product of the ray class groups of the
component field orders, using the projections of `g` as finite moduli.
Use `infinite_places = pi -> ...` to supply places on the field
`codomain(pi)` for each component.

```@docs
Hecke.ray_class_group(::Hecke.AssociativeAlgebraOrderIdeal)
```

## Locally free class groups

For an order in a semisimple algebra, `locally_free_class_group(O)` returns
its locally free class group as a finite abelian group. It requires
maximal-order, residue-algebra and ray-class arithmetic for the relevant
rings. Ray-class arithmetic must be available for the center fields
in their native representation. In particular, relative number-field
centers still require a ray-class backend.

The computation uses the largest two-sided ideal of a maximal overorder
contained in `O`. The `GRH` keyword is passed to the number-field class-group
computations.

`locally_free_class_group_with_map(O)` also returns a map from full,
locally free right ideals to their classes over the same coefficient
rings. It accepts fractional right `O`-lattices in `algebra(O)` as well.

```@docs
Hecke.locally_free_class_group(::Hecke.AssociativeAlgebraOrder)
Hecke.locally_free_class_group_with_map(::Hecke.AssociativeAlgebraOrder)
```
