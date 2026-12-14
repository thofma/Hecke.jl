@doc raw"""
    is_locally_free(O::AssociativeAlgebraOrder, L::AssociativeAlgebraLattice,
                    p; side = :right)
    is_locally_free(I::AssociativeAlgebraOrderIdeal, p; side = :right)
    is_locally_free(L::AssociativeAlgebraLattice, p; side = :right)

Return whether the full lattice is free of rank one over `O` at `p` on
the specified side. In the two-argument forms, use the distinguished
acting order. Fractional lattices are supported.
"""
function Hecke.is_locally_free(O::AssociativeAlgebraOrder,
                              L::AssociativeAlgebraLattice, p;
                              side::Symbol = :right)
  @req is_full_lattice(L) "The lattice must be full"
  return first(_local_generator(O, L, p; side, with_generator = false))
end

@doc raw"""
    is_locally_free_with_data(O::AssociativeAlgebraOrder,
                              L::AssociativeAlgebraLattice, p; side = :right)
    is_locally_free_with_data(I::AssociativeAlgebraOrderIdeal, p; side = :right)
    is_locally_free_with_data(L::AssociativeAlgebraLattice, p; side = :right)

Return `(true, x)` if the full lattice is free of rank one at `p` on the
specified side, with `x` in the lattice as an ambient algebra element.
For `side = :right`, `x*O` is contained in the lattice and agrees with it
after localization at `p`. For `side = :left`, the same holds for `O*x`.
Otherwise return `(false, zero(algebra(O)))`, where `O` is the acting order.
"""
function is_locally_free_with_data(O::AssociativeAlgebraOrder,
                                   L::AssociativeAlgebraLattice, p;
                                   side::Symbol = :right)
  @req is_full_lattice(L) "The lattice must be full"
  return _local_generator(O, L, p; side)
end

function _local_generator(O::AssociativeAlgebraOrder,
                          L::AssociativeAlgebraLattice, p;
                          side::Symbol, with_generator::Bool = true)
  @req side in (:left, :right) "The side must be :left or :right"
  @req ambient_space(L) === algebra(O) "The ambient algebras do not agree"
  @req coefficient_ring(L) === base_ring(O) "The coefficient rings do not agree"
  @req base_ring(L) === O || base_ring(L) === base_ring(O) "The lattice has a different acting order"
  L = lattice(algebra(O), O, L; side)
  A = algebra(O)
  B, f = quo(O, p)
  iszero(L) && return true, zero(A)
  V, q = quotient_vector_space(underlying_module(L), p)
  lift(v) = A(ambient_coordinates(preimage(q, v)))
  reduce(x) = q(elem_in_module(L(x)))
  act(a, b) = side === :left ? a*b : b*a
  bV = [lift(v) for v in basis(V)]

  # Bley--Wilson, Computations in relative algebraic K-groups, Section 4.2:
  # Nakayama reduces the local generator problem to the semisimple top L/JL.
  # The embedded reduction supplies actual lifts, including coefficient
  # ideals and denominators, so L need not be an integral ideal.
  J = radical(B)
  C, g = quo(B, J)
  rows = zero_matrix(base_ring(V), dim(J)*dim(V), dim(V))
  i = 0
  for b in basis(J), v in bV
    i += 1
    a = elem_in_algebra(preimage(f, b))
    rows[i, :] = coordinates(reduce(act(a, v)))
  end
  N = preimage(q, rows)
  W, h = quotient_vector_space(underlying_module(L), N, p)
  top(x) = h(elem_in_module(L(x)))
  components = decompose(C)

  if !with_generator || !Hecke.is_finite(base_ring(V))
    # A simple artinian algebra has a unique simple module. Equality of
    # multiplicities is equivalent to equality of dimensions. A module is
    # cyclic exactly when each multiplicity is at most that in the regular
    # module, including nonsplit division-algebra components.
    for (S, iota) in components
      e = elem_in_algebra(preimage(f, preimage(g, iota(one(S)))))
      component = zero_matrix(base_ring(W), dim(V), dim(W))
      for (i, v) in enumerate(bV)
        component[i, :] = coordinates(top(act(e, v)))
      end
      rank(component) <= dim(S) || return false, zero(A)
    end
    with_generator || return true, zero(A)
    # Generator existence is now certified. Over an infinite field its
    # failure locus lies in the zero set of a nonzero maximal minor.
    # In positive characteristic sample in the field, not only its prime
    # subfield. Avoid split-matrix recognition of division components.
    F = base_ring(V)
    bB = [elem_in_algebra(preimage(f, b)) for b in basis(B)]
    witness = zero_matrix(F, dim(B), dim(V))
    for attempt in 1:100
      bound = dim(V) + attempt
      c = if iszero(characteristic(F))
        [F(Hecke.rand(-bound:bound)) for _ in 1:dim(V)]
      else
        try
          [Hecke.rand(F, 0:bound) for _ in 1:dim(V)]
        catch err
          err isa MethodError || rethrow()
          error("Random generation over the infinite residue field is not supported")
        end
      end
      x = lift(V(c))
      for (i, b) in enumerate(bB)
        witness[i, :] = coordinates(reduce(act(b, x)))
      end
      rank(witness) == dim(V) && return true, x
    end
    error("Failed to find a generator of the certified cyclic lattice")
  end

  x = zero(A)
  for (S, iota) in components
    T, TtoS = Hecke._as_algebra_over_center(S)
    D, TtoD = Hecke._as_matrix_algebra(T)
    n = Hecke._matdeg(D)
    liftS(s) = elem_in_algebra(preimage(f, preimage(g, iota(s))))
    liftD(d) = liftS(TtoS(preimage(TtoD, d)))
    e = liftD(D[1])
    Z, ZtoS = center(S)
    z = [liftS(ZtoS(c)) for c in basis(Z)]

    # For S = Mat_n(Z), the regular module has n copies of the simple
    # module. Thus eW has dimension at most n over Z if W is cyclic.
    # Select a Z-basis by testing independence of its Z-orbits over the
    # residue field.
    selected = elem_type(A)[]
    span = zero_matrix(base_ring(W), 0, dim(W))
    r = 0
    for v in bV
      b = act(e, v)
      orbit = zero_matrix(base_ring(W), dim(Z), dim(W))
      for j in 1:dim(Z)
        orbit[j, :] = coordinates(top(act(z[j], b)))
      end
      enlarged = vcat(span, orbit)
      s = rank(enlarged)
      if s > r
        push!(selected, b)
        span = enlarged
        r = s
      end
    end
    length(selected) <= n || return false, zero(A)
    for j in eachindex(selected)
      # E_j1 transports eW for left modules; E_1j does so for right modules.
      u = zero_matrix(base_ring(D), n, n)
      if side === :left
        u[j, 1] = one(base_ring(D))
      else
        u[1, j] = one(base_ring(D))
      end
      x += act(liftD(D(u)), selected[j])
    end
  end
  x = lift(reduce(x))
  # Certify that x generates L/pL. Nakayama gives the local equality;
  # when L is full, equality of coefficient ranks also gives freeness.
  witness = zero_matrix(base_ring(V), dim(B), dim(V))
  for (i, b) in enumerate(basis(B))
    a = elem_in_algebra(preimage(f, b))
    witness[i, :] = coordinates(reduce(act(a, x)))
  end
  @assert rank(witness) == dim(V)
  return true, x
end

@doc raw"""
    is_locally_principal(I::AssociativeAlgebraOrderIdeal, p; side = :right)

Return whether `I` is principal over `base_ring(I)` at `p` on the specified
side. Use `:right` for `I_p = x*O_p` and `:left` for `I_p = O_p*x`, where
`O = base_ring(I)`. Zero ideals and ideals of smaller rank are supported.
"""
function is_locally_principal(I::AssociativeAlgebraOrderIdeal, p;
                              side::Symbol = :right)
  return first(_local_generator(base_ring(I), underlying_lattice(I), p;
                                side, with_generator = false))
end

@doc raw"""
    is_locally_principal_with_data(I::AssociativeAlgebraOrderIdeal, p;
                                   side = :right)

Return `(true, x)` if `I` is principal at `p` on the specified side, where
`x` belongs to `I` and is returned as an ambient algebra element. For
`side = :right`, `x*O` is contained in `I` and agrees with `I` after
localization at `p`. For `side = :left`, the same holds for `O*x`.
Otherwise return `(false, zero(algebra(O)))`, where `O = base_ring(I)`.
"""
function is_locally_principal_with_data(I::AssociativeAlgebraOrderIdeal, p;
                                        side::Symbol = :right)
  return _local_generator(base_ring(I), underlying_lattice(I), p; side)
end

function Hecke.is_locally_free(O::AssociativeAlgebraOrder,
                              I::AssociativeAlgebraOrderIdeal, p;
                              side::Symbol = :right)
  @req base_ring(I) === O "The ideal belongs to a different order"
  return Hecke.is_locally_free(O, underlying_lattice(I), p; side)
end

Hecke.is_locally_free(I::AssociativeAlgebraOrderIdeal, p;
                     side::Symbol = :right) =
  Hecke.is_locally_free(base_ring(I), I, p; side)

Hecke.is_locally_free(L::AssociativeAlgebraLattice{<:AssociativeAlgebraOrder},
                     p; side::Symbol = :right) =
  Hecke.is_locally_free(base_ring(L), L, p; side)

function is_locally_free_with_data(O::AssociativeAlgebraOrder,
                                   I::AssociativeAlgebraOrderIdeal, p;
                                   side::Symbol = :right)
  @req base_ring(I) === O "The ideal belongs to a different order"
  return is_locally_free_with_data(O, underlying_lattice(I), p; side)
end

is_locally_free_with_data(I::AssociativeAlgebraOrderIdeal, p;
                          side::Symbol = :right) =
  is_locally_free_with_data(base_ring(I), I, p; side)

is_locally_free_with_data(L::AssociativeAlgebraLattice{<:AssociativeAlgebraOrder},
                          p; side::Symbol = :right) =
  is_locally_free_with_data(base_ring(L), L, p; side)

@doc raw"""
    locally_free_basis(O::AssociativeAlgebraOrder, L, p; side = :right)
    locally_free_basis(I::AssociativeAlgebraOrderIdeal, p; side = :right)
    locally_free_basis(L::AssociativeAlgebraLattice, p; side = :right)

Return an ambient algebra element generating the lattice at `p` on the
specified side. Throw an error if the lattice is not locally free of rank one.
"""
function Hecke.locally_free_basis(O::AssociativeAlgebraOrder,
                                 L::Union{AssociativeAlgebraLattice,
                                          AssociativeAlgebraOrderIdeal}, p;
                                 side::Symbol = :right)
  fl, x = is_locally_free_with_data(O, L, p; side)
  @req fl "The lattice is not locally free of rank one at the prime"
  return x
end

Hecke.locally_free_basis(I::AssociativeAlgebraOrderIdeal, p;
                        side::Symbol = :right) =
  Hecke.locally_free_basis(base_ring(I), I, p; side)

Hecke.locally_free_basis(L::AssociativeAlgebraLattice{<:AssociativeAlgebraOrder},
                        p; side::Symbol = :right) =
  Hecke.locally_free_basis(base_ring(L), L, p; side)
