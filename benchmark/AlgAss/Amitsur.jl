# From the Hecke project root:
# julia --project=. --threads=1 benchmark/AlgAss/Amitsur.jl [case IDs...]
# With no IDs, run the 19 seeded splitter cases. Select M5-Q-stress
# explicitly to run the non-Galois quintic with a fixed generator.
# Results go to stdout as CSV. Validation takes place outside the timer.

using Hecke, LinearAlgebra, Random

function amitsur_benchmark_cases()
  K, r = quadratic_field(2)
  I, _ = quadratic_field(-1)
  J, _ = quadratic_field(-7)
  _, z = polynomial_ring(K, "z")
  L, _ = number_field(z^2 - 3, "b")
  return [
    ("M2-Q-i", "Q", QQ, 2, false, 2, true, 5),
    ("M2-Q-s", "Q", QQ, 2, false, 1, true, 5),
    ("H-Q", "Q", QQ, 2, true, 11, false, 5),
    ("M3-Q-i", "Q", QQ, 3, false, 3, true, 5),
    ("M3-Q-m", "Q", QQ, 3, false, 4, true, 5),
    ("M3-Q-s", "Q", QQ, 3, false, 2, true, 5),
    ("M2-K", "Qsqrt2", K, 2, false, 11, true, 5),
    ("H-K", "Qsqrt2", K, 2, true, 11, false, 5),
    ("H-I", "Qi", I, 2, true, 11, true, 5),
    ("H-J", "Qsqrt-7", J, 2, true, 445, false, 5),
    ("M2-L", "Qsqrt2sqrt3", L, 2, false, 11, true, 5),
    ("M4-Q-m", "Q", QQ, 4, false, 3, true, 3),
    ("M4-Q-s", "Q", QQ, 4, false, 29, true, 3),
    ("M4-Q-p", "Q", QQ, 4, false, 117, true, 3),
    ("M4-Q-t", "Q", QQ, 4, false, 17, true, 3),
    ("M4-Q-i", "Q", QQ, 4, false, 772, true, 3),
    ("M5-Q-m", "Q", QQ, 5, false, 65, true, 3),
    ("M5-Q-t", "Q", QQ, 5, false, 47, true, 3),
    ("M5-Q-i", "Q", QQ, 5, false, 4729, true, 3),
  ]
end

function check_amitsur_benchmark(A, result, expected)
  ok, h = result
  B = basis(A)
  @assert ok == expected
  @assert domain(h) === A
  @assert base_ring(codomain(h)) === base_ring(A)
  if ok
    @assert h(one(A)) == one(codomain(h))
    @assert rank(basis_matrix(h.(B))) == dim(A)
    @assert all(h(a * b) == h(a) * h(b) for a in B, b in B)
    k = base_ring(A)
    @assert k === QQ || all(h(gen(k) * a) == gen(k) * h(a) for a in B)
  else
    @assert all(x -> iszero(h(x)), B)
  end
end

function record_amitsur_benchmark(tag, base, n, factors, seed, rep, trial)
  println(join((tag, base, n, factors, seed, rep, trial.time * 1000,
                trial.bytes, trial.gctime * 1000), ","))
  flush(stdout)
end

function amitsur_benchmark(tag, base, k, n, hamilton, seed, expected, reps)
  new_algebra() = first(StructureConstantAlgebra(
    hamilton ? quaternion_algebra(k, -1, -1) : matrix_algebra(k, n)))
  Random.seed!(seed)
  g = Hecke.Amitsur.splitting_data(new_algebra()).g
  factors = join(sort([degree(f) for (f, _) in factor(g)]), "+")
  for rep in 0:reps
    A = new_algebra()
    GC.gc()
    Random.seed!(seed)
    trial = @timed is_split_with_map(A)
    check_amitsur_benchmark(A, trial.value, expected)
    rep == 0 && continue
    record_amitsur_benchmark(tag, base, n, factors, seed, rep, trial)
  end
end

function amitsur_quintic_stress()
  _, t = polynomial_ring(QQ, "t")
  g = t^5 - t - 1
  M = matrix_algebra(QQ, 5)
  A, _ = StructureConstantAlgebra(M)
  u = A(coefficients(M(companion_matrix(g))))
  V = zero_matrix(QQ, 5, 5)
  V[5, 1] = QQ(1)
  v = A(coefficients(M(V)))
  to_A = Hecke.Amitsur.basis_change(Hecke.powers(u, 4), v)
  # This selected case uses the prescribed generator and a single sample.
  GC.gc()
  trial = @timed Hecke.Amitsur.split_with_map(A, (; u, v, g, to_A))
  check_amitsur_benchmark(A, trial.value, true)
  record_amitsur_benchmark("M5-Q-stress", "Q", 5, "5", "", 1, trial)
end

function run_amitsur_benchmarks(selected = ARGS)
  BLAS.set_num_threads(1)
  cases = amitsur_benchmark_cases()
  available = [first.(cases); "M5-Q-stress"]
  all(in(available), selected) ||
    error("Unknown case ID. Available cases " * join(available, ", "))
  println(stderr, "Julia ", VERSION, ", Hecke ", pathof(Hecke),
          ", Julia threads ", Threads.nthreads(), ", BLAS threads ", BLAS.get_num_threads())
  println("case,base,n,factor_degrees,seed,repeat,ms,allocated_bytes,gc_ms")
  for c in cases
    (isempty(selected) || first(c) in selected) && amitsur_benchmark(c...)
  end
  "M5-Q-stress" in selected && amitsur_quintic_stress()
  return nothing
end

if abspath(PROGRAM_FILE) == @__FILE__
  run_amitsur_benchmarks()
end
