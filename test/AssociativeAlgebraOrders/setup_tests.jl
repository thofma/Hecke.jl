if !isdefined(@__MODULE__, :AlgebraOrders)
  const AlgebraOrders = Hecke.AssociativeAlgebraOrders
end

if !isdefined(@__MODULE__, :algebra_order_test_rings)
  # Triples (R, Frac(R), p), with p a nonzero nonunit of R, for Z,
  # F_7[t], and the valuation ring of F_7(t) at infinity.
  function algebra_order_test_rings()
    F, t = rational_function_field(GF(7), "t")
    return ((ZZ, QQ, QQ(2)),
            (parent(numerator(t)), F, t),
            (localization(F, degree), F, inv(t)))
  end
end

if !isdefined(@__MODULE__, :algebra_order_dedekind_test_rings)
  function algebra_order_dedekind_test_rings()
    K, a = quadratic_field(-5)
    R = maximal_order(K)
    I = fractional_ideal(ideal(R, 2, R(1 + a)))
    S = maximal_order(Hecke.GenOrd(ZZ, K))
    J = fractional_ideal(first(prime_decomposition(S, ZZ(2)))[1])
    kt, t = rational_function_field(GF(5), :t; cached = false)
    F, b = function_field(polynomial(kt, [-t^3 - t - 1, 0, 1]);
                          cached = false)
    T = finite_maximal_order(F)
    P = fractional_ideal(ideal(T, t, T(b - 1)))
    U = infinite_maximal_order(F)
    Q = F(inv(t))*fractional_ideal(ideal(U, one(U)))
    return ((R, K, I, K(2)), (S, K, J, K(2)),
            (T, F, P, F(t)), (U, F, Q, F(inv(t))))
  end
end
