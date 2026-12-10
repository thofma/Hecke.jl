```@meta
CurrentModule = Hecke.EmbeddedModules
CollapsedDocStrings = true
DocTestSetup = Hecke.doctestsetup()
```

# Embedded modules

An embedded module is an $R$-module contained in $S^n$, where $R$ and $S$ are
commutative rings and $R$ embeds into $S$. In particular, $S$ may be $R$ itself
or an overring such as the fraction field of $R$. Typical examples are
$\mathbf Z$-modules in $\mathbf Q^n$ and modules over a polynomial ring or a
Dedekind domain inside a corresponding ambient module.

The aim is to provide a ring-agnostic interface for working with such modules.
Users of the interface should be able to construct modules, test membership and
containment, obtain bases and coordinates, and perform operations such as sums
and intersections without having to know how the module is represented.

Internally, the appropriate representation depends on the coefficient ring.
Modules over principal ideal domains can be described by ordinary matrices and
computed using suitable normal forms, such as Hermite or Popov forms, while
modules over Dedekind domains require pseudo-matrices and pseudo-Hermite normal
forms. `EmbeddedModule` hides these matrix and pseudo-matrix details behind a
common interface so that higher-level code can be written independently of
this distinction.

Matrices in this interface act on the right: their rows are generators or
basis elements of the embedded module.

## Associative algebra lattices

!!! warning "Experimental API"
    `AssociativeAlgebraLattice` and the associated order and ideal interfaces
    are experimental. Their APIs may change in future releases.

`AssociativeAlgebraLattice{RingType, AmbientType}` represents a coefficient
lattice in an associative algebra or a `ModAlgAss`, optionally equipped with
an action of an associative algebra order. Its embedded module stores all
coefficient-module data, including pseudo-bases over supported Dedekind domains.

The acting ring and coefficient ring have different roles:

| Accessor | Meaning |
|:--|:--|
| `base_ring(L)` | the acting order, or the coefficient ring for a scalar lattice |
| `coefficient_ring(L)` | the commutative PID or Dedekind domain used for coordinates |
| `ambient_space(L)` | the ambient algebra or algebra module |
| `algebra(L)` | the algebra itself, or the algebra acting on the ambient module |
| `Hecke.underlying_module(L)` | the embedded coefficient module |
| `Hecke.coefficient_lattice(L)` | the same coefficient lattice with the order action forgotten |

The coefficient-lattice view shares its embedded module with `L`. Treat the
basis, coefficient ideals, ambient object, and acting ring as fixed after
construction. Cached data may be populated, but defining data must not be
mutated independently through shared views.

`rank(L)` is the rank over the coefficient ring. Likewise, `basis(L)` returns a
coefficient-ring basis as ambient elements; it does not assert freeness over
the acting order. Over Dedekind domains use `Hecke.pseudo_basis(L)`. Zero and
smaller-rank lattices are supported.

For example, the following constructs both scalar and order lattices:

```julia
A = matrix_algebra(QQ, 2)
C = lattice(A, ZZ, basis(A))
O = Hecke.AssociativeAlgebraOrders.order(C)
L = lattice(A, O, C; side = :right)
V = Hecke.Amodule(A, matrix.(basis(A)))
M = lattice(V, O, identity_matrix(QQ, 2))
```

Matrices and pseudo-matrices specify a coefficient module. Order-lattice
construction checks that this module is stable under the declared action.
Use `generate = true` to take its order span instead. Algebra ambients support
`:left`, `:right`, and `:twosided`; `ModAlgAss` ambients support right actions.
Over Dedekind domains, stability and generation use the coefficient ideals of
both pseudo-bases. `check = false` skips stability verification, while parent,
ring, and dimension checks remain active.

Lattice equality includes the acting ring and declared action. Use
`Hecke.coefficient_lattice` to compare the underlying subsets or to perform only
coefficient-linear operations. General algebra multiplication can forget an
order action; only actions that are necessarily preserved are retained.

A lattice element converts to its ambient element using `Hecke.elem_in_ambient(x)`.
For algebra ambients `Hecke.elem_in_algebra(x)` remains available.

### Ideal representation

An `AssociativeAlgebraOrder` stores a coefficient lattice in its algebra.
An `AssociativeAlgebraOrderIdeal` instead stores an order lattice in that
algebra. Its distinguished order and sidedness are obtained from the stored
lattice. Thus `Hecke.AssociativeAlgebraOrders.underlying_lattice(I)` is an
`O`-lattice, while `Hecke.coefficient_lattice(I)` is an `R`-lattice.

Ideal construction requires containment in the distinguished order, even with
`check = false`. It imposes no full-rank requirement. Ideal equality and hashing
use the distinguished order and underlying subset, independently of whether
the stored lattice declares a left, right, or two-sided action.

Residue algebras and maximal orders are documented under
[orders in associative algebras](@ref associative-algebra-orders).

`ModAlgAssLat` remains a separate type with its existing constructors and
algorithms. `AssociativeAlgebraLattice` is developed alongside it for a gradual
migration. Construct a lattice of the new type in a module ambient by using a
coefficient ring or an `AssociativeAlgebraOrder` as its acting ring.

## Construction

```@docs
embedded_module
```

Here `R` is the coefficient ring, `S` is an overring of `R`, and the rows of
`G` generate an $R$-module in $S^n$. The case `R === S` is allowed. For a
principal ideal domain, `G` is an ordinary matrix. For a Dedekind domain, it is
a pseudo-matrix whose coefficient ideals specify the multiples allowed for
each row.

By default the rows of `G` are only assumed to generate the module. A basis is
computed and cached when it is first needed. Setting `is_basis_matrix = true`
declares that `G` is already a basis matrix or a pseudo-basis matrix. For a
full-rank module, `inverse` can be used to supply the inverse of that basis
matrix and avoid computing it later.

The optional `overstructure` identifies the ambient mathematical object whose
coordinates are represented by $S^n$. For example, an order lattice uses its
ambient algebra as the overstructure. It does not affect the module itself,
but it is used when deciding whether two embedded modules are compatible.

```@example embedded_modules_integer
using Hecke

M = Hecke.embedded_module(ZZ, QQ, QQ[2 0; 0 3])

@assert Hecke.ring(M) === ZZ
@assert Hecke.overring(M) === QQ
@assert Hecke.overstructure(M) === nothing
@assert Hecke.ambient_rank(M) == 2
nothing
```

The zero module in $S^n$ can be constructed without first creating an empty
matrix:

```@example embedded_modules_integer
Z = Hecke.zero_embedded_module(ZZ, QQ, 2)
@assert rank(Z) == 0
@assert Hecke.ambient_rank(Z) == 2
nothing
```

## Elements and coordinates

An `EmbeddedModuleElem` can store both coordinates with respect to a module
basis or pseudo-basis and coordinates in the ambient space. Either is computed
from the other when needed and then cached.

The low-level constructors `_element_from_coordinates` and
`_element_from_ambient_coordinates` are useful to code that wraps embedded
modules in a higher-level structure. The former takes basis coordinates over
$R$ for a PID, or pseudo-basis coordinates in the coefficient ideals for a
Dedekind domain. The latter takes a vector over $S$ and checks membership in
the module. Passing `check = false` skips this membership check and should
only be done when containment is already known.

```@example embedded_modules_integer
a = Hecke._element_from_coordinates(M, ZZRingElem[2, -1])
@assert parent(a) === M
@assert coordinates(a) == ZZRingElem[2, -1]
@assert Hecke.ambient_coordinates(a) == QQFieldElem[4, -3]

b = Hecke._element_from_ambient_coordinates(M, QQFieldElem[4, 6])
@assert coordinates(b) == ZZRingElem[2, 2]
nothing
```

Ambient vectors can be tested for membership directly. Their entries must
belong to the ambient ring.

```@example embedded_modules_integer
@assert QQFieldElem[4, 6] in M
@assert !(QQFieldElem[1, 0] in M)
nothing
```

For a Dedekind domain, a `PseudoElement` pairs an ambient element with a
fractional coefficient ideal. Membership of such a pseudo-element means that
all coefficient-ideal multiples of the element lie in the embedded module. The
functions `element` and `fractional_ideal` return its two components.

## Bases and generators

The input generators and the computed basis are intentionally separate. This
allows construction to remain cheap and lets the implementation choose the
normal-form algorithm appropriate for `R`.

| Function | Meaning |
|:--|:--|
| `generator_matrix(M)` | the original generating matrix or pseudo-matrix |
| `basis(M)` | a basis of module elements for PID coefficients |
| `basis_matrix(M)` | a basis matrix over the overring, for PID coefficients |
| `basis_pmatrix(M)` | a pseudo-basis matrix, for Dedekind coefficients |
| `rank(M)` | the rank of the module over `ring(M)` |
| `ambient_rank(M)` | the dimension $n$ of the ambient space $S^n$ |
| `has_full_rank(M)` | whether `rank(M) == ambient_rank(M)` |
| `basis_matrix_inverse(M)` | the inverse of a full-rank PID basis matrix |

For PID coefficients, `basis_matrix(M)` is a matrix over `overring(M)`.
`basis_matrix_components(M)` gives an integral numerator matrix over `ring(M)`
and a common denominator. For Dedekind coefficients, use `basis_pmatrix(M)`;
its matrix and coefficient ideals are available through `matrix` and
`coefficient_ideals`. Calling `basis_matrix(M)` for a Dedekind module throws
an error, including when the module happens to be free.

Likewise, `coordinates(x)` returns coefficient-ring basis coordinates for a
PID module and throws for a Dedekind module. Use `pseudo_coordinates(x)` for
the latter: its entries lie in the overring and in the respective coefficient
ideals of the pseudo-basis. In both cases, `ambient_coordinates(x)` gives
coordinates in the fixed ambient space. These accessor conventions also
apply to associative algebra lattices and orders.

```@docs
basis_matrix(::EmbeddedModule{_PID})
basis_pmatrix(::EmbeddedModule{_DD})
pseudo_coordinates
```

```@example embedded_modules_integer
@assert rank(M) == 2
@assert Hecke.has_full_rank(M)
@assert basis_matrix(M) == QQ[2 0; 0 3]
@assert Hecke.basis_matrix_components(M) == (ZZ[2 0; 0 3], ZZ(1))
nothing
```

## Containment and set-theoretic operations

Two embedded modules are compatible when they have identical coefficient
rings, ambient rings, and overstructures, and have the same ambient rank. The
overstructures are compared by identity. Use `is_compatible(M, N)` to test this
condition.

The common interface provides:

- `x in M` for element membership;
- `issubset(N, M)` for module containment;
- `M + N` for the sum;
- `intersect(M, N)` for the intersection;
- `M == N` for equality as embedded modules; and
- `module_index(N, M)` for the index ideal in the coefficient ring when `N` is
  contained in `M` and both have the same rank. It is independent of the chosen
  bases or pseudo-bases and supports PID and maximal Dedekind coefficients.
  Over a PID, use `gen` for a normalized generator.

Except for equality, binary module operations require compatible operands and
throw an error otherwise. The resulting sum and intersection retain the common
overstructure.

```@example embedded_modules_integer
N = Hecke.embedded_module(ZZ, QQ, QQ[4 0; 0 6])

@assert Hecke.is_compatible(M, N)
@assert issubset(N, M)
@assert M + N == M
@assert intersect(M, N) == N
@assert Hecke.module_index(N, M) == ideal(ZZ, 4)
nothing
```

### Local containment and gluing

Use `is_subset_locally(M, N, p)` and `is_equal_locally(M, N, p)` to compare
localizations. These operations allow modules of smaller ambient rank.
`lattice_with_local_conditions(M, primes, modules)` replaces the specified
localizations of `M` and keeps every other localization. All input modules
must have the same fraction-field span. Prime arguments are prime elements
over PIDs and nonzero prime ideals over maximal Dedekind orders, including
finite and infinite function-field orders.

```@docs
Hecke.is_subset_locally(::Hecke.EmbeddedModule, ::Hecke.EmbeddedModule, ::Any)
Hecke.is_equal_locally(::Hecke.EmbeddedModule, ::Hecke.EmbeddedModule, ::Any)
Hecke.lattice_with_local_conditions(::Hecke.EmbeddedModule, ::Any, ::AbstractVector)
```

### Intersection with a rational space

`Hecke.intersect_with_rational_space(M, B)` intersects `M` with the row space
of `B` over `K = overring(M)`, the fraction field of its coefficient ring.
The rows of `B` may be dependent. The result retains the coefficient ring and
ambient coordinates of `M`, including when `M` has smaller rank.

The computation uses a right annihilator `Q` of `B` and solves the relations
`c*(P*Q) = 0` on the basis or pseudo-basis matrix `P` of `M`. PID coefficients
use integral relations after clearing denominators. Over supported maximal
Dedekind orders, the relations retain the pseudo-basis coefficient ideals.
This constructs the intersection directly, without an intermediate image
module or module map.

```@docs
Hecke.intersect_with_rational_space
```

```@example embedded_module_rational_intersection
using Hecke
M = Hecke.embedded_module(ZZ, QQ, identity_matrix(QQ, 2))
N = Hecke.intersect_with_rational_space(M, QQ[2 0])
@assert N == Hecke.embedded_module(ZZ, QQ, QQ[1 0])
@assert Hecke.intersect_with_rational_space(M, QQ[1//3 0]) == N
@assert Hecke.intersect_with_rational_space(M, QQ[2 2; 3 3]) ==
        Hecke.embedded_module(ZZ, QQ, QQ[1 1])
nothing
```

### Images under ambient linear maps

```@docs
Hecke.EmbeddedModules.linear_image
```

### Preimages under ambient linear maps

For an injective row-coordinate map `x -> x*B` from `K^m` to the ambient
space of `M`, `preimage(B, M)` returns the embedded module
`{x in K^m | x*B in M}`. The matrix must be over `K = overring(M)`, have
`ambient_rank(M)` columns, and have full row rank. The target module `M`
may have smaller rank. Noninjective matrices are rejected because their
preimages contain a nonzero `K`-subspace.

The computation first calls `Hecke.intersect_with_rational_space(M, B)`.
It then solves `X*B = P` for the intersection's basis or pseudo-basis matrix
`P`, retaining its coefficient ideals over Dedekind domains. The result uses
source coordinates, with the same coefficient ring and overring as `M`.
Set `overstructure` to the source ambient object; its default is `nothing`.

```@docs
Hecke.preimage(::MatElem, ::EmbeddedModule)
```

```@example embedded_module_ambient_preimage
using Hecke
M = Hecke.embedded_module(ZZ, QQ, identity_matrix(QQ, 2))
B = QQ[2 0]
N = preimage(B, M)
@assert N == Hecke.embedded_module(ZZ, QQ, QQ[1//2;;])
V = Ref(:source_space)
P = preimage(QQ[1 1], M; overstructure = V)
@assert P == Hecke.embedded_module(ZZ, QQ, QQ[1;;]; overstructure = V)
@assert Hecke.overstructure(P) === V
nothing
```

### Preimages under algebra embeddings

For a matrix-backed algebra morphism `f` over a common scalar field,
`Hecke._preimage(f, M)` computes the preimage of an embedded module in
`codomain(f)`. It requires `Hecke.overstructure(M) === codomain(f)` and
sets the result's ambient object to `domain(f)`. The morphism must be
injective and preserve the identity: `f(one(domain(f))) == one(codomain(f))`.
The computation uses the stored matrix and the module preimage operation,
retaining PID or Dedekind coefficient data even for smaller-rank modules.

For an order `O` in `codomain(f)`, `preimage(f, O)` returns the order
`{x in domain(f) | f(x) in O}` over `base_ring(O)`. Multiplicativity and
unitality ensure that the module preimage is a ring containing the identity;
the full rank of `O` and injectivity ensure that it is a full lattice.

```@docs
Hecke.preimage(::Hecke.AbsAlgAssMor, ::Hecke.AssociativeAlgebraOrder)
```

In particular, pulling back an order along the center embedding gives its
center order in the center algebra:

```@example algebra_order_embedding_preimage
using Hecke
A = matrix_algebra(QQ, 2)
S = Hecke.AssociativeAlgebraOrders.order(A, ZZ, basis(A))
C, iota = center(A)
Z = preimage(iota, S)
@assert algebra(Z) === C && base_ring(Z) === ZZ
@assert Z == Hecke.AssociativeAlgebraOrders.order(C, ZZ, [one(C)])
@assert Hecke.overstructure(Hecke.underlying_module(Z)) === C
nothing
```

### Centers of orders

`center(S)` returns `(Z, iota)`, where `Z` is the center order over
`base_ring(S)`. Its ambient algebra is the center of `algebra(S)`, and
`iota` is the order inclusion from `Z` to `S`. Repeated calls return the same
order and map. This supports PIDs and supported maximal Dedekind coefficient
rings.

```@docs
Hecke.center(::Hecke.AssociativeAlgebraOrder)
```

```@example algebra_order_embedding_preimage
Z, iota = center(S)
@assert domain(iota) === Z && codomain(iota) === S
@assert iota(one(Z)) == one(S)
@assert preimage(iota, twosided_ideal(S, 2)) == twosided_ideal(Z, 2)
@assert center(S)[1] === Z && center(S)[2] === iota
nothing
```

### Indices of associative algebra lattices

For PID and supported maximal Dedekind coefficients,
`Hecke.module_index(N, L; check = true)` delegates to the underlying modules
and returns an ideal of `coefficient_ring(L)`. The lattices must be compatible
and have the same rank. By default, it also checks that `N` is contained in
`L`. Equal lattices, including zero lattices, have the unit ideal as their
index ideal.

```@example lattice_indices
using Hecke
A = matrix_algebra(QQ, 2)
b = basis(A)
L = Hecke.lattice(A, ZZ, b[1:2])
@assert Hecke.module_index(2*L, L) == ideal(ZZ, 4)
@assert gen(Hecke.module_index(2*L, L)) == 4
nothing
```

### Ordinary ideal norms

`norm(I::Hecke.AssociativeAlgebraOrderIdeal)` computes the ordinary norm
relative to `base_ring(I)`. Over a PID it returns a normalized generator of
the index ideal in the fraction field; over a supported maximal Dedekind
domain it returns a fractional coefficient ideal. Rank-deficient ideals have
norm zero, and the ideal of a zero-dimensional order has norm one. The order
need not be maximal, and the ideal need not be invertible.

```@docs
Hecke.norm(::Hecke.AssociativeAlgebraOrderIdeal)
```

```@example algebra_order_ideal_norm
using Hecke
A = matrix_algebra(QQ, 2)
O = Hecke.AssociativeAlgebraOrders.order(A, ZZ, basis(A))
I = right_ideal(O, A(QQ[2 1; 0 1]))
@assert norm(I) == QQ(4)
@assert ideal(ZZ, ZZ(norm(I))) == Hecke.module_index(I, O)
@assert iszero(norm(left_ideal(O, A(QQ[1 0; 0 0]))))
nothing
```

## Duality and bilinear operations

For a full embedded lattice in its fraction-field ambient space, `dual(M)`
uses the bilinear coordinate pairing: its elements pair integrally with every
element of `M`. It preserves the coefficient ring and tracks the dual ambient
object separately. The cached double dual is the original module.

`Hecke.EmbeddedModules.bilinear_image(M, N, f, d)` forms the module generated
by all `f(m, n)`, using a bilinear function on ambient coordinate vectors.
`Hecke.EmbeddedModules.bilinear_preimage(L, M, f, d)` returns the lattice of
vectors `x` for which `f(x, M)` lies in `L`. The target lattice `L` must have
full rank, and the pulled-back forms must span the full source dual; otherwise
the preimage contains a vector subspace and cannot be represented as a lattice.

These operations handle ordinary bases and Dedekind pseudo-bases in the
module backend. For a pseudo-basis with rows `b[i]` and ideals `I[i]`, the
dual uses the inverse transpose and ideals `inv(I[i])`; bilinear images use
products of the two source coefficient ideals. The pseudo-basis conventions
follow [Coh00](@cite), Section 1.4, with basis vectors stored as rows.

```@docs
Hecke.dual(::EmbeddedModule)
Hecke.EmbeddedModules.bilinear_image
Hecke.EmbeddedModules.bilinear_preimage
```

```@example embedded_module_duality
using Hecke
M = Hecke.embedded_module(ZZ, QQ, QQ[2 1; 0 3])
D = dual(M)
@assert dual(D) === M
pairing = (x, y) -> [sum(x[i]*y[i] for i in eachindex(x))]
U = Hecke.embedded_module(ZZ, QQ, identity_matrix(QQ, 1))
@assert Hecke.EmbeddedModules.bilinear_image(M, D, pairing, 1) == U
@assert Hecke.EmbeddedModules.bilinear_preimage(U, M, pairing, 2;
          overstructure = Hecke.overstructure(D)) == D
nothing
```

## Discriminants

`discriminant(M, G)` is the discriminant of the restriction to `M` of the
bilinear form whose matrix in ambient coordinates is `G`. It is an
integral coefficient-ring element over a PID and an integral ideal over a
supported maximal Dedekind ring.

```@docs
Hecke.discriminant(::Hecke.EmbeddedModule, ::MatElem)
```

## Maps

For PID coefficients, `hom(M, X, images)` assigns images to `basis(M)` in
order. Alternatively, `hom(M, X, [x1 => y1, ...])` accepts generating elements
of `M` and checks that they generate `M` and that every relation maps to zero.
Both return an `EmbeddedModuleMap`, evaluated with `f(x)` or `image(f, x)`.

For maps between embedded PID modules, `preimage(f, y)` lifts an element in
the image; `image(f)` and `kernel(f)` return modules. Use `is_injective(f)`,
`is_surjective(f)`, and `is_bijective(f)` to test the corresponding properties.

```@example embedded_modules_integer
b, c = basis(M), basis(N)
f = hom(M, N, c)
g = hom(M, N, [b[1] => c[1], b[2] => c[2],
               b[1] + b[2] => c[1] + c[2]])
@assert f(b[1]) == g(b[1]) == c[1]
@assert preimage(f, c[2]) == b[2]
@assert image(f) == N && is_bijective(f)
nothing
```

Assignments also support Dedekind domains, including nonfree modules.
Use actual module generators as sources. Generation and all coefficient-ring
relations are checked, including for redundant assignments and targets with
torsion. For embedded codomains, the resulting maps support the same image,
kernel, and lifting operations as matrix-backed Dedekind maps.

```@docs
hom(::EmbeddedModule{_DD}, ::Any, ::Vector{<:Pair})
```

### Maps of associative algebra lattices

Maps of associative algebra lattices wrap maps of their underlying embedded
modules. They are linear over the common acting ring; the ambient objects may
differ. For order lattices, construction also checks compatibility with the
order action. Use coefficient-lattice views for arbitrary coefficient-linear
maps. With PID coefficients, `hom(L, N, A)` accepts a matrix in basis
coordinates. This constructor throws an error for non-PID coefficient rings.
For PID coefficients, `hom(L, N, images)` assigns images to
`basis(L)` in order, and `hom(L, N, [x1 => y1, ...])` specifies images of
generators. Entries may be lattice elements with the exact parent or ambient
algebra elements, which are checked for lattice membership.

For a general codomain `X`, `hom(L, X, images)` and
`hom(L, X, [x1 => y1, ...])` delegate to the embedded-module constructors.
The codomain must support the coefficient ring's scalar action, and every
image must have `X` as its exact parent. Sources in generator assignments
may be lattice elements with parent `L` or ambient algebra elements in `L`.

Evaluate with `f(x)` or `image(f, x)` for a lattice element `x`.
Preimages, kernels, images, and the injectivity, surjectivity, and bijectivity
predicates are available when supported by the underlying embedded-module map,
accessible through `Hecke.underlying_map(f)`. A preimage is a lattice element,
and a kernel is a lattice in the domain's ambient object. For a lattice
codomain, `image(f)` returns a lattice in its ambient object; for a module
codomain, it returns a module.

```@example lattice_maps
using Hecke
A = matrix_algebra(QQ, 2)
b = basis(A)
L = Hecke.lattice(A, ZZ, b[1:2])
N = Hecke.lattice(A, ZZ, [b[3]])
f = hom(L, N, [2*b[3], 3*b[3]])
x = L(4*b[1] - b[2])
@assert f(x) == N(5*b[3])
@assert f(preimage(f, N(b[3]))) == N(b[3])
@assert image(f) == N && rank(kernel(f)) == 1
@assert compose(id_hom(L), f)(x) == f(x)
h = hom(L, ZZ, ZZRingElem[2, 3])
@assert h(x) == 5
g = hom(L, QQ, [L(b[1]) => QQ(1//2), b[2] => QQ(3)])
@assert g(x) == -1
nothing
```

## Quotients

For `N` contained in `M`, `quo(M, N)` returns `(Q, f)`, where `Q`
represents $M/N$ and `f` is the surjective projection from `M` to `Q`.
Its kernel is `N` and its image is `Q`; `preimage(f, y)` chooses a
representative in `M`.

For PID coefficients, `Hecke.quotient_vector_space(M, p)` and
`Hecke.quotient_vector_space(M, N, p)` return `(V, f)` for `M/pM` and `M/N`
over `R/(p)`, where `R = Hecke.ring(M)` and `p` is prime in `R`. The second
form requires `pM` contained in `N` and `N` contained in `M`.

```@example embedded_modules_integer
Q, MtoQ = quo(M, N)
x = Hecke._element_from_coordinates(M, ZZRingElem[1, 0])
y = Hecke._element_from_coordinates(M, ZZRingElem[2, 0])
@assert !iszero(MtoQ(x))
@assert iszero(MtoQ(y))

W, MtoW = Hecke.quotient_vector_space(M, ZZ(2))
@assert dim(W) == rank(M)
@assert kernel(MtoW) == N

V, MtoV = Hecke.quotient_vector_space(M, N, ZZ(2))
@assert dim(V) == 2
@assert !iszero(MtoV(x))
@assert iszero(MtoV(y))
@assert MtoV(preimage(MtoV, MtoV(x))) == MtoV(x)
nothing
```

Over a Dedekind domain `O`, pass a nonzero prime ideal `p` to obtain an `O/p`
vector space. Absolute simple number field orders and generic orders,
including finite and infinite function field orders, are supported, with
fractional coefficient ideals. The form with a submodule `N` requires
`pM` contained in `N` and `N` contained in `M`. Both forms return
`(V, f)`, the vector space and projection. The reduction constructs and stores
the residue field map internally. It is available through `Hecke.ring_map(f)`.

```@example embedded_modules_dedekind_reduction
using Hecke
K, a = quadratic_field(-5)
O = maximal_order(K)
p = ideal(O, 2, O(1 + a))
I = inv(K(2))*fractional_ideal(p)
M = Hecke.embedded_module(O, K, pseudo_matrix(O, identity_matrix(K, 2), [I, I]))
N = Hecke.embedded_module(O, K, pseudo_matrix(O, K[1 1; 0 1], [I, p*I]))
V, f = Hecke.quotient_vector_space(M, p)
W, g = Hecke.quotient_vector_space(M, N, p)
@assert dim(V) == 2 && dim(W) == 1
@assert kernel(g) === N
@assert f(preimage(f, V([1, 0]))) == V([1, 0])
@assert g(preimage(g, W([1]))) == W([1])
nothing
```

```@example embedded_modules_function_field_reduction
using Hecke
kt, t = rational_function_field(GF(5), :t)
K, a = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]))
O = finite_maximal_order(K)
p = first(prime_decomposition(O, base_ring(O)(t)))[1]
I = inv(K(t))*fractional_ideal(p)
M = Hecke.embedded_module(O, K, pseudo_matrix(O, identity_matrix(K, 2), [I, I]))
N = Hecke.embedded_module(O, K, pseudo_matrix(O, K[1 1; 0 1], [I, p*I]))
V, f = Hecke.quotient_vector_space(M, p)
W, g = Hecke.quotient_vector_space(M, N, p)
@assert dim(V) == 2 && dim(W) == 1
@assert f(preimage(f, V([1, 0]))) == V([1, 0])
@assert g(preimage(g, W([1]))) == W([1])
nothing
```

For a residue-vector-space projection `f` of embedded modules,
`preimage(f, C)` returns the module mapping into the row space of `C`.
The matrix must be over the residue field with one column per coordinate
of the target vector space. In particular, the zero subspace pulls back
to the kernel and the whole vector space pulls back to the domain.

```@docs
Hecke.preimage(::Hecke.EmbeddedModuleMap{<:Hecke.EmbeddedModule, <:Hecke.Generic.FreeModule}, ::MatElem)
```

### Quotients of associative algebra lattices

`quo(L, N)` returns the coefficient-module quotient supplied by the embedded
module backend, together with a projection from `L`. This applies to both
coefficient lattices and order lattices over supported PID or Dedekind
coefficients. The quotient carries its coefficient-module structure; no order
action is attached. `Hecke.quotient_vector_space` similarly returns the
backend's residue vector space directly.

For PID coefficients, `Hecke.quotient_vector_space(L, p)` and
`Hecke.quotient_vector_space(L, N, p)` return a vector space over `R/(p)`
and its projection, where `R = coefficient_ring(L)` and `p` is prime. The latter
requires `pL` contained in `N` and `N` contained in `L`. The residue field map
is constructed and stored internally. Retrieve it with `Hecke.ring_map(f)`.
These constructions delegate to the underlying embedded modules. Their
projections accept lattice elements, return lattice elements from `preimage`,
and return kernel lattices. Composites ending in an embedded module retain
the embedded-module operations. Other codomains, including quotient modules
and vector spaces, use generic map composition.

```@example lattice_quotients
using Hecke
A = matrix_algebra(QQ, 2)
b = basis(A)
L = Hecke.lattice(A, ZZ, b[1:2])
N = 3*L
Q, q = quo(L, N)
V, f = Hecke.quotient_vector_space(L, ZZ(3))
ZZtoF = Hecke.ring_map(f)
W, g = Hecke.quotient_vector_space(L, N, ZZ(3))
x = L(5*b[1] - b[2])
@assert dim(V) == dim(W) == 2
@assert q(preimage(q, q(x))) == q(x)
@assert f(preimage(f, f(x))) == f(x)
@assert g(preimage(g, g(x))) == g(x)
@assert image(f) === V && kernel(q) == kernel(f) == kernel(g) == N
@assert f(2*x) == ZZtoF(ZZ(2))*f(x)
nothing
```

## Colons of associative algebra lattices

For compatible full lattices in a unital algebra, `colon(L, M; side = :left)`
returns the coefficient lattice of elements `x` satisfying `x*M` contained in
`L`. Use `side = :right` for the condition that `M*x` is contained in `L`.
Both PID and supported maximal Dedekind coefficient rings are supported.
Colons use the multiplication pairing and embedded-module bilinear preimages;
the lattice layer does not distinguish ordinary bases from pseudo-bases.

The internal functions `Hecke._left_order_module(L)` and
`Hecke._right_order_module(L)` return the embedded modules of left and right
multipliers preserving `L`. Both results are cached on `L`.

```@example lattice_colons
using Hecke
A = matrix_algebra(QQ, 2)
E = Hecke.lattice(A, ZZ, basis(A))
d = A(QQ[2 0; 0 1])
L = d*E
C = colon(L, L)
@assert C == d*E*inv(d)
@assert colon(L, L; side = :right) == E
@assert Hecke._left_order_module(L) == Hecke.underlying_module(C)
@assert Hecke._right_order_module(L) == Hecke.underlying_module(E)
nothing
```

## Conductors and ideal inverses

For compatible orders `O` contained in `S`, `conductor(O, S; side = :left)`
returns the elements `x` of `O` satisfying `S*x` contained in `O`. With
`side = :right`, the condition is `x*S` contained in `O`. These side conventions
agree with the legacy conductor interface. The result is an integral two-sided
ideal of `O` and a left or right ideal of `S`, respectively. The option
`side = :twosided` returns the largest two-sided ideal of `S` contained in
`O`, with base ring `S`.

`Hecke.central_conductor(O, S)` returns an integral ideal of `center(S)[1]`.
If `(Z, iota) = center(S)`, it consists of the central elements `z` with
`iota(z)*S` contained in `O`. The left and right conditions agree, so this
operation has no side parameter. The calculation applies to nonmaximal center
orders.

`is_invertible(I)` returns `(flag, J)` for an integral ideal or a fractional
algebra lattice. Its inverse identities, interpreted as coefficient modules,
are `I*J = left_order(I)` and `J*I = right_order(I)`. For order lattices, the
acting order must also equal the multiplier order on each declared side. A
right ideal can therefore have a different left order. A two-sided ideal is
tested relative to its acting order on both sides. Full rank alone does not
guarantee invertibility.

`inv(I)` requires this test to succeed and returns `J`. The result is a
possibly fractional lattice with the opposite declared action, including when
`I` is an integral ideal wrapper. On failure, `is_invertible` still returns a
lattice candidate, which need not be an inverse, while `inv` throws an error.

Conductors and inverses use only module products, colons, and containment, over
both PIDs and supported maximal Dedekind domains. They do not require trace,
discriminant, or maximal-order computations in the ambient algebra.

```@docs
Hecke.conductor(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraOrder)
Hecke.central_conductor(::Hecke.AssociativeAlgebraOrder, ::Hecke.AssociativeAlgebraOrder)
Hecke.is_invertible(::Hecke.AssociativeAlgebraLattice)
Hecke.inv(::Hecke.AssociativeAlgebraLattice)
Hecke.is_invertible(::Hecke.AssociativeAlgebraOrderIdeal)
Hecke.inv(::Hecke.AssociativeAlgebraOrderIdeal)
```

```@example algebra_order_conductor_inverse
using Hecke
A = matrix_algebra(QQ, 2)
C = lattice(A, ZZ, basis(A))
S = Hecke.AssociativeAlgebraOrders.order(C)
e11, e21, e12, e22 = basis(A)
O = Hecke.AssociativeAlgebraOrders.order(
      lattice(A, ZZ, [e11, e12, 2*e21, e22]))
F = conductor(O, S)
@assert base_ring(F) === O
@assert is_left_ideal(F) && is_right_ideal(F)
@assert Hecke.coefficient_lattice(F) == C*A(QQ[2 0; 0 1])

Z, iota = center(S)
FZ = Hecke.central_conductor(O, S)
@assert base_ring(FZ) === Z
@assert Hecke.coefficient_lattice(FZ) ==
        2*Hecke.AssociativeAlgebraOrders.underlying_lattice(Z)
ZO, _ = center(O)
@assert ZO == Z && isone(conductor(ZO, Z))
@assert !isone(FZ)

I = right_ideal(S, A(QQ[2 1; 0 1]))
flag, J = is_invertible(I)
@assert flag && inv(I) === J
@assert Hecke.coefficient_lattice(I*J) ==
        Hecke.AssociativeAlgebraOrders.underlying_lattice(left_order(I))
@assert Hecke.coefficient_lattice(J*I) == C
@assert inv(J) == Hecke.AssociativeAlgebraOrders.underlying_lattice(I)
nothing
```

## Examples

### Legacy algebra orders and ideals

`Hecke.to_old_world(O)` returns a cached map to an `AlgAssAbsOrd` over a PID or
an `AlgAssRelOrd` over a number-field order. The ambient algebra and coefficient
ring stay identical. The map converts order elements, algebra lattices, and
integral ideal wrappers; its preimage converts legacy elements and ideals.
Fractional and smaller-rank lattices are supported. Function-field Dedekind
domains have no corresponding legacy order representation.

```@docs
Hecke.to_old_world
```

Legacy ideal arithmetic can drop sidedness metadata. A preimage without
certified sidedness returns a coefficient lattice. Request `side = :left`,
`:right`, or `:twosided` to check the desired action explicitly. Preimages of
legacy ideals always return lattices, since those ideals can be fractional.

```@example algebra_order_legacy_bridge
using Hecke
A = matrix_algebra(QQ, 2)
C = lattice(A, ZZ, basis(A))
O = Hecke.AssociativeAlgebraOrders.order(C)
f = Hecke.to_old_world(O)
I = lattice(A, O, 2*C; side = :twosided)
J = f(I) + f(I)
L = preimage(f, J; side = :twosided)
@assert L == I
@assert Hecke.coefficient_lattice(f \ J) == 2*C
@assert f \ f(one(O)) == one(O)
nothing
```

### Coefficient modules

The same interface applies to polynomial rings and degree localizations. The
choice of normal form is hidden from the caller.

```@example embedded_modules_function_fields
using Hecke

K, x = rational_function_field(QQ, "x")
R = parent(numerator(x))

M = Hecke.embedded_module(R, K, K[x 0; 0 1])
@assert typeof(x)[x, x + 1] in M
@assert !(typeof(x)[K(1), K(0)] in M)

Rinf = localization(K, degree)
Minf = Hecke.embedded_module(Rinf, K, K[1//x 0; 0 1])
@assert typeof(x)[inv(x), (x + 1)//x] in Minf
@assert !(typeof(x)[K(1), K(0)] in Minf)
nothing
```

Over a Dedekind domain, construction uses a pseudo-matrix, but accessors and
set-theoretic operations have the same interface. See also
[Pseudo-matrices](@ref PMatLink).

```@example embedded_modules_dedekind
using Hecke

K, = quadratic_field(5)
O = maximal_order(K)
P = pseudo_matrix(identity_matrix(K, 2))
M = Hecke.embedded_module(O, K, P)

v = elem_type(K)[K(1), K(0)]
w = elem_type(K)[K(1)//2, K(0)]
@assert Hecke._pseudo_element(v, O) in M
@assert !(Hecke._pseudo_element(w, O) in M)

N = Hecke.embedded_module(O, K, 2*basis_pmatrix(M))
@assert M + N == M
@assert intersect(M, N) == N
nothing
```
