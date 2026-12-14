@testset "IntegralForms" begin

  @testset "Discriminant" begin
    A = [i for i in -12:13]
    C = [1,1,0,0,1,1,0,0,1,1,0,0,0,1,0,0,1,1,0,0,1,1,0,0,1,1]
    @test is_discriminant.(A) == C
  end

  @testset "Conductor" begin
    A = [5, 8, 12, 13, 17, 20, 21, 24, 28, 29, 32, 33, 37, 40, 41, 44, 45, 48,
         52, 53, 56, 57, 60, 61, 65, 68, 69, 72, 73, 76, 77, 80, 84, 85, 88,
         89, 92, 93, 96, 97, 101, 104, 105, 108, 109, 112, 113, 116, 117, 120,
         124, 125, 128, 129, 132, 133, 136, 137, 140, 141, 145, 148, 149, 152,
         153, 156, 157, 160, 161, 164, 165, 168, 172, 173, 176, 177, 180, 181,
         184, 185, 188, 189, 192, 193, 197, 200, 201, 204, 205, 208, 209, 212,
         213, 216, 217, 220, 221, 224, 228, 229, 232, 233, 236, 237, 240, 241,
         244, 245, 248, 249, 252, 253, 257, 260, 261, 264, 265, 268, 269, 272,
         273, 276, 277, 280, 281, 284, 285, 288, 292, 293, 296, 297, 300, 301,
         304, 305, 308, 309, 312, 313, 316, 317, 320, 321, 325, 328, 329, 332,
         333, 336, 337, 340, 341, 344, 345, 348, 349, 352, 353, 356, 357, 360,
         364, 365, 368, 369, 372, 373, 376, 377, 380, 381, 384, 385, 388, 389,
         392, 393, 396, 397, 401, 404, 405, 408, 409, 412, 413, 416, 417, 420,
         421, 424, 425, 428, 429, 432, 433, 436, 437, 440, 444, 445, 448, 449,
         452, 453, 456, 457, 460, 461, 464, 465, 468, 469, 472, 473, 476, 477,
         480, 481, 485, 488, 489, 492, 493, 496, 497, 500, 501, 504, 505, 508,
         509, 512, 513, 516, 517, 520, 521, 524, 525, 528, 532, 533, 536, 537,
         540, 541, 544, 545, 548, 549, 552, 553, 556, 557, 560, 561, 564, 565,
         568, 569, 572, 573, 577, 580, 581, 584, 585, 588, 589, 592, 593, 596,
         597, 600, 601, 604, 605, 608, 609, 612, 613, 616, 617, 620, 621, 624,
         628, 629, 632, 633, 636, 637, 640, 641, 644, 645, 648, 649, 652, 653,
         656, 657, 660, 661, 664, 665, 668, 669, 672, 673, 677, 680, 681, 684,
         685, 688, 689, 692, 693, 696, 697, 700, 701, 704, 705, 708, 709, 712,
         713, 716, 717, 720, 721, 724, 725, 728, 732, 733, 736, 737, 740, 741,
         744, 745, 748, 749, 752, 753, 756, 757, 760, 761, 764, 765, 768, 769,
         772, 773, 776, 777, 780, 781, 785, 788, 789, 792, 793, 796, 797, 800,
         801, 804, 805, 808, 809, 812, 813, 816, 817, 820, 821, 824, 825, 828,
         829, 832, 833, 836, 837, 840, 844, 845, 848, 849, 852, 853, 856, 857,
         860, 861, 864, 865, 868, 869, 872, 873, 876, 877, 880, 881, 884, 885,
         888, 889, 892, 893, 896, 897, 901, 904, 905, 908, 909, 912, 913, 916,
         917, 920, 921, 924, 925, 928, 929, 932, 933, 936, 937, 940, 941, 944,
         945, 948, 949, 952, 953, 956, 957, 960, 964, 965, 968, 969, 972, 973,
         976, 977, 980, 981, 984, 985, 988, 989, 992, 993, 996, 997, 1000]
    Acond = [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1,
             1, 1, 1, 2, 1, 3, 1, 1, 1, 4, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3,
             1, 2, 1, 2, 3, 1, 1, 5, 4, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 3, 1,
             1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 6, 1, 1, 1, 1, 3, 4, 1, 1, 5, 1, 1,
             1, 4, 1, 2, 1, 3, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 7, 1, 1,
             3, 1, 1, 2, 3, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1, 6, 2, 1, 1, 3,
             5, 1, 2, 1, 2, 1, 1, 1, 1, 1, 8, 1, 5, 1, 1, 1, 3, 4, 1, 2, 1, 1,
             1, 1, 1, 2, 1, 2, 1, 3, 1, 1, 2, 3, 2, 1, 1, 1, 1, 1, 4, 1, 2, 1,
             7, 1, 3, 1, 1, 2, 9, 1, 1, 1, 1, 2, 1, 2, 1, 1, 5, 1, 1, 6, 1, 2,
             1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1, 4, 1, 6, 1, 1, 1, 1, 3, 2, 1,
             1, 1, 1, 1, 1, 2, 1, 10, 1, 3, 1, 1, 1, 8, 3, 2, 1, 1, 1, 1, 5, 4,
             2, 1, 1, 1, 3, 1, 2, 1, 2, 3, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1,
             1, 2, 1, 1, 3, 7, 1, 4, 1, 2, 1, 5, 1, 1, 11, 2, 1, 6, 1, 1, 1, 1,
             3, 2, 2, 1, 1, 1, 1, 7, 4, 1, 2, 1, 9, 1, 1, 1, 4, 3, 2, 1, 1, 1,
             1, 1, 2, 1, 1, 1, 1, 3, 1, 2, 1, 2, 3, 1, 1, 5, 1, 4, 1, 2, 1, 1,
             1, 1, 1, 12, 1, 2, 5, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 6, 1,
             1, 1, 1, 3, 8, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 10, 3, 2,
             1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 5, 3, 1, 8, 7, 2, 3, 1, 1, 13, 4, 1,
             2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 1, 3, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1,
             4, 1, 1, 1, 1, 1, 3, 4, 1, 2, 1, 1, 1, 1, 5, 2, 1, 2, 1, 3, 1, 1,
             1, 2, 3, 2, 1, 1, 1, 1, 1, 4, 2, 1, 11, 1, 9, 1, 4, 1, 14, 3, 1,
             1, 1, 1, 2, 1, 2, 1, 5]
    @test conductor.(A) == Acond
  end

  @testset "FundamentalDiscriminant" begin
    @test is_fundamental_discriminant(12) == true
    @test is_fundamental_discriminant(-12) == false
    D = [1, 5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 37, 40, 41, 44, 53, 56, 57,
         60, 61, 65, 69, 73, 76, 77, 85, 88, 89, 92, 93, 97, 101, 104, 105,
         109, 113, 120, 124, 129, 133, 136, 137]
    @test all(is_fundamental_discriminant, D)
    D = map(x -> -x, [3, 4, 7, 8, 11, 15, 19, 20, 23, 24, 31, 35, 39, 40, 43,
                      47, 51, 52, 55, 56, 59, 67, 68, 71, 79, 83, 84, 87, 88,
                      91, 95, 103])
    @test all(is_fundamental_discriminant, D)

    @test fundamental_discriminant(20) == 5
    @test fundamental_discriminant(-20) == -20
  end

  @testset "DefiniteForms" begin
    @test is_negative_definite(binary_quadratic_form(-2, 3, -2)) == true
    @test is_positive_definite(binary_quadratic_form(2, -3, 2)) == true
    @test is_indefinite(binary_quadratic_form(1, 3, 1)) == true
    @test is_positive_definite(binary_quadratic_form(1, 3, 1)) == false
    @test is_negative_definite(binary_quadratic_form(1, 3, 1)) == false
  end

  @testset "Reduction" begin
    @test is_reduced(binary_quadratic_form(1, 2, 3)) == false
    @test is_reduced(binary_quadratic_form(2, 1, 3)) == true
    @test is_reduced(binary_quadratic_form(1, -1, 1)) == false
    @test is_reduced(binary_quadratic_form(1, 1, 1)) == true
    @test is_reduced(binary_quadratic_form(-1, 2, 2)) == true
    # indefinite
    @test is_reduced(binary_quadratic_form(1, 9, 4)) == false
    @test is_reduced(binary_quadratic_form(1, 5, -1)) == true
    # square discriminant: the boundary abs(sqrt(D) - 2*abs(a)) == b is attained
    @test is_reduced(binary_quadratic_form(0, 3, 2)) == false
    @test is_reduced(binary_quadratic_form(0, 2, 3)) == false
    @test is_reduced(binary_quadratic_form(3, 3, 0)) == false
    @test is_reduced(binary_quadratic_form(0, 4, 5)) == false
    @test is_reduced(binary_quadratic_form(2, 3, 0)) == true
    @test is_reduced(binary_quadratic_form(1, 3, 0)) == true
    @test is_reduced(binary_quadratic_form(0, 3, 0)) == true
    # reduction of a primitive reducible form lands on a reduced form
    for (a, b, c) in [(15, -7, 0), (15, 7, 0), (2, 5, 3), (1, 4, 3), (6, 5, 1),
                      (4, 8, 3), (3, 7, 2), (5, 9, 4)]
      f = binary_quadratic_form(a, b, c)
      is_square(discriminant(f)) && is_primitive(f) || continue
      @test is_reduced(Hecke.reduction(f))
    end
    @test Hecke.reduction(binary_quadratic_form(195751, 37615, 1807)) == binary_quadratic_form(1, 1, 1)
    @test Hecke.reduction(binary_quadratic_form(33, 11, 5)) == binary_quadratic_form(5, -1, 27)
    @test Hecke.reduction(binary_quadratic_form(15, 0, 15)) == binary_quadratic_form(15, 0, 15)

    q1 = binary_quadratic_form(15, -7, 0)
    q1red = Hecke.reduction(q1)
    @test is_reduced(q1red)

    q2 = binary_quadratic_form(15, 7, 0)
    q2red = Hecke.reduction(q2)
    @test is_reduced(q2red)
    @test is_equivalent(q1, q2)
  end

  @testset "Definite reduction" begin
    # the unique reduced form properly equivalent to a definite form
    f = binary_quadratic_form(10, 34, 31)
    g, T = Hecke.reduction_with_transformation(f)
    @test g == binary_quadratic_form(3, 0, 7)
    @test T == matrix(ZZ, 2, 2, [-2, 1, 1, -1])
    # [BV07, Example 5.3.10]
    f = binary_quadratic_form(195751, 37615, 1807)
    g, T = Hecke.reduction_with_transformation(f)
    @test g == binary_quadratic_form(1, 1, 1)
    @test T == matrix(ZZ, 2, 2, [-22, -49, 229, 510])
    # |b| = |a| or a = c, where the sign of b is fixed by is_reduced
    for (a, b, c) in [(2, -2, 3), (3, -2, 3), (1, -1, 1), (-2, -2, -3),
                      (-3, -2, -3), (-1, -1, -1)]
      f = binary_quadratic_form(a, b, c)
      @test Hecke.reduction(f) == binary_quadratic_form(a, abs(b), c)
    end
    Vs = [matrix(ZZ, 2, 2, [2, 1, 1, 1]), matrix(ZZ, 2, 2, [0, -1, 1, 7]),
          matrix(ZZ, 2, 2, [-5, 3, 3, -2])]
    for a in 1:8, b in -12:12, c in 1:8, s in (1, -1)
      b^2 < 4 * a * c || continue
      f = binary_quadratic_form(s * a, b, s * c)
      g, T = Hecke.reduction_with_transformation(f)
      @test is_reduced(g) && sign(g[1]) == s && Hecke.reduction(f) == g
      @test Hecke._action(f, T) == g && det(T) == 1
      @test all(V -> Hecke.reduction(Hecke._action(f, V)) == g, Vs)
    end
    # coefficients beyond Int
    V = matrix(ZZ, 2, 2, [ZZ(2)^70 + 1, ZZ(2)^70, 1, 1])
    f = Hecke._action(binary_quadratic_form(1, 1, 6), V)
    g, T = Hecke.reduction_with_transformation(f)
    @test g == binary_quadratic_form(1, 1, 6) && Hecke._action(f, T) == g

    f = binary_quadratic_form(2, 1, 3)
    g = binary_quadratic_form(2, -1, 3)
    @test !is_equivalent(f, g)
    @test is_equivalent(f, g, proper = false)
    @test is_equivalent(f, Hecke._action(f, Vs[3]))
    # GL_2(ZZ) acts without the factor det(U) of [BV07, (2.4)]
    @test !is_equivalent(f, binary_quadratic_form(-2, 1, -3), proper = false)
  end

  @testset "Composition" begin
    @test Hecke.reduction(compose(binary_quadratic_form(2, 2, 1), binary_quadratic_form(5, 4, 1))) == binary_quadratic_form(1, 0, 1)
    @test Hecke.reduction(compose(binary_quadratic_form(1, 1, 6), binary_quadratic_form(1, 1, 6))) == binary_quadratic_form(1, 1, 6)
    @test Hecke.reduction(compose(binary_quadratic_form(2, -1, 3), binary_quadratic_form(2, -1, 3))) == binary_quadratic_form(2, 1, 3)
  end

  @testset "Cycle" begin

    A1 = [binary_quadratic_form(1, 7, -6), binary_quadratic_form(6, 5, -2), binary_quadratic_form(2, 7, -3), binary_quadratic_form(3, 5, -4),
    binary_quadratic_form(4, 3, -4), binary_quadratic_form(4, 5, -3), binary_quadratic_form(3, 7, -2), binary_quadratic_form(2, 5, -6), binary_quadratic_form(6, 7, -1)]

    @test cycle(binary_quadratic_form(1,7,-6)) == A1

    A2 = [binary_quadratic_form(1, 8, -3), binary_quadratic_form(3, 4, -5), binary_quadratic_form(5, 6, -2), binary_quadratic_form(2, 6, -5),
    binary_quadratic_form(5, 4, -3), binary_quadratic_form(3, 8, -1)]

    @test cycle(binary_quadratic_form(1,8,-3)) == A2

    A3 = [binary_quadratic_form(14, 17, -2), binary_quadratic_form(2, 19, -5), binary_quadratic_form(5, 11, -14)]
    @test cycle(binary_quadratic_form(14, 17, -2)) == A3
  end

  @testset "CanSolve" begin
    @test can_solve_with_solution(binary_quadratic_form(3,2,2), 28) == (true, (2, 2))
    @test can_solve_with_solution(binary_quadratic_form(2,1,3), 3) == (true, (0, 1))
    @test can_solve_with_solution(binary_quadratic_form(2,1,3), 5) == (false, (0, 0))
    @test can_solve_with_solution(binary_quadratic_form(2,1,3), 6) == (true, (1, 1))
    @test can_solve_with_solution(binary_quadratic_form(2,-1,3), 3) == (true, (0, 1))
    @test can_solve_with_solution(binary_quadratic_form(2,-1,3), 5) == (false, (0, 0))
    @test can_solve(binary_quadratic_form(2,-1,3), 6)
    @test can_solve_with_solution(binary_quadratic_form(1,1,6), 3) == (false, (0, 0))
    @test !can_solve(binary_quadratic_form(1,1,6), 5)
    @test can_solve_with_solution(binary_quadratic_form(1,1,6), 6) == (true, (0, 1))

    # solutions with y == 0
    f = binary_quadratic_form(1, 0, 5)
    @test f(2, 0) == 4
    @test can_solve(f, 4)
    @test can_solve_with_solution(f, 4) == (true, (2, 0))
    @test can_solve_with_solution(binary_quadratic_form(1, 0, 7), 9) == (true, (3, 0))

    # a definite form represents nothing of the opposite sign
    @test !can_solve(binary_quadratic_form(1, 0, 1), -1)
    @test can_solve_with_solution(binary_quadratic_form(1, 0, 1), -1) == (false, (0, 0))
    @test !can_solve(binary_quadratic_form(-1, 0, -1), 1)

    # negative definite forms
    @test can_solve(binary_quadratic_form(-1, 0, -1), -5)
    let (fl, (x, y)) = can_solve_with_solution(binary_quadratic_form(-1, 0, -1), -5)
      @test fl && binary_quadratic_form(-1, 0, -1)(x, y) == -5
    end

    # every form represents 0
    @test can_solve_with_solution(binary_quadratic_form(1, 0, 1), 0) == (true, (0, 0))

    # no overflow for large targets
    @test can_solve_with_solution(binary_quadratic_form(1, 0, 1), ZZ(10)^30 + 1) ==
          (true, (ZZ(10)^15, ZZ(1)))

    # exhaustive check against a naive search
    for a in -4:4, b in -4:4, c in -4:4
      b^2 - 4*a*c < 0 || continue
      f = binary_quadratic_form(a, b, c)
      for n in -12:12
        fl, (x, y) = can_solve_with_solution(f, n)
        naive = any(f(ZZ(u), ZZ(v)) == n for u in -30:30, v in -30:30)
        @test fl == naive
        @test fl == can_solve(f, n)
        fl && @test f(x, y) == n
      end
    end
  end

  @testset "PrimeForm" begin
    f = prime_form(ZZ(17), ZZ(1237))
    @test discriminant(f) == 17 && f[1] == 1237
    f = prime_form(ZZ(12), ZZ(743))
    @test discriminant(f) == 12 && f[1] == 743
    # a form [p, b, c] of discriminant d exists if and only if
    # b^2 = d mod 4p has a solution; p = 2 included
    for d in [-200:-3; 5:200], p in ZZ.(collect(PrimesSet(2, 59)))
      is_discriminant(ZZ(d)) && !is_square(d) || continue
      sols = count(b -> mod(b^2 - d, 4 * p) == 0, 0:(2 * p - 1))
      @test Hecke._number_of_primeforms(ZZ(d), p) == sols
      if sols == 0
        @test_throws ErrorException prime_form(ZZ(d), p)
      else
        f = prime_form(ZZ(d), p)
        @test discriminant(f) == d && f[1] == p
      end
    end
    @test prime_form(ZZ(-7), ZZ(2)) ==
          binary_quadratic_form(ZZ(2), ZZ(1), ZZ(1))
    # 5 is not a square modulo 8
    @test_throws ArgumentError Hecke._sqrtmod4P(ZZ(5), ZZ(2))
    # every d, discriminant or not: the helpers count and find the b with
    # b^2 = d mod 4p, or throw
    for d in -200:200, p in ZZ.(collect(PrimesSet(2, 59)))
      sols = count(b -> mod(b^2 - d, 4 * p) == 0, 0:(2 * p - 1))
      @test Hecke._number_of_primeforms(ZZ(d), p) == sols
      if sols == 0
        @test_throws ArgumentError Hecke._sqrtmod4P(ZZ(d), p)
      else
        @test mod(Hecke._sqrtmod4P(ZZ(d), p)^2 - d, 4 * p) == 0
      end
    end
    # d = 2 and d = 7 are not discriminants: no b at p = 2
    @test Hecke._number_of_primeforms(ZZ(2), ZZ(2)) == 0
    @test_throws ArgumentError Hecke._sqrtmod4P(ZZ(2), ZZ(2))
    @test Hecke._number_of_primeforms(ZZ(7), ZZ(2)) == 0
    @test_throws ArgumentError Hecke._sqrtmod4P(ZZ(7), ZZ(2))
    # p must be prime
    for p in [1, 4, 6, -2, 0]
      @test_throws ArgumentError prime_form(ZZ(-7), ZZ(p))
    end
  end

  @testset "Equivalent" begin
    f = binary_quadratic_form(ZZRingElem(-1), ZZRingElem(0), ZZRingElem(3))
    g = Hecke.reduction(f)
    @test g[1] == -1 && g[2] == 2 && g[3] == 2
    g, T = Hecke.reduction_with_transformation(f)
    @test g[1] == -1 && g[2] == 2 && g[3] == 2
    @test T == matrix(ZZ, 2, 2, [-1, 1, 0, -1])
    @test Hecke._buchmann_vollmer_action(f, T) == g

    # TODO: We do not have equivalence for indefinite types :(
    # f = binary_quadratic_form(4, 4, 15)
    # g = binary_quadratic_form(4, -4, 15)
    # is_equivalent(f, g)

    f = binary_quadratic_form(33, 11, 5)
    #g = reduction(f)
    #@test g == binary_quadratic_form(5, -1, 27)
    #@test is_equivalent(f, g)
    #@test !is_equivalent(f, binary_quadratic_form(3, 4, 5))

    f = binary_quadratic_form(9, 8, -7)
    g = binary_quadratic_form(9, -8, -7)
    @test Hecke.is_locally_equivalent(f, g)
    @test is_equivalent(f, g, proper = false)
    @test !is_equivalent(f, g, proper = true)

    f = binary_quadratic_form(0, 4, 2)
    g = binary_quadratic_form(2, 4, 0)
    @test Hecke.is_locally_equivalent(f, g)
    @test is_equivalent(f, g, proper = false)

    f = binary_quadratic_form(ZZRingElem(3), ZZRingElem(4), ZZRingElem(-2))
    g = binary_quadratic_form(ZZRingElem(-2), ZZRingElem(4), ZZRingElem(3))
    @test is_equivalent(f, g)
    @test is_equivalent(f, g, proper = false)
    @test Hecke.is_locally_equivalent(f, g)

    f = binary_quadratic_form(2, -120, 1785)
    g = binary_quadratic_form(10, -120, 357)
    @test !is_equivalent(f, g)
    @test !Hecke.is_locally_equivalent(f, g)
    @test !is_equivalent(f, g, proper = false)

  end

  @testset "Automormorphism group" begin
    g = binary_quadratic_form(3, 1, -3)
    gens = automorphism_group_generators(g)
    @test all(T -> Hecke._action(g, T) == g, gens)
    @assert all(T -> abs(det(T)) == 1, gens)
    @assert any(T -> det(T) == -1, gens) # g is ambiguous

    g = binary_quadratic_form(0, 3, 0)
    gens = automorphism_group_generators(g)
    @test gens == [ZZ[-1 0;0 -1], ZZ[0 1; 1 0]]

    g = binary_quadratic_form(-2, 1, 0)
    gens = automorphism_group_generators(g)
    @test gens == [ZZ[-1 0; 0 -1], ZZ[-2 1; -3 2]]

    g = binary_quadratic_form(-4, 3, 0)
    gens = automorphism_group_generators(g)
    @test gens == [ZZ[-1 0; 0 -1], ZZ[-4 3; -5 4]]

    g = binary_quadratic_form(-4, 16, 0)
    gens = automorphism_group_generators(g)
    @test gens == [ZZ[-1 0; 0 -1], ZZ[-1 4; 0 1]]

    g = binary_quadratic_form(1, 2, 0)
    gens = automorphism_group_generators(g)
    @test length(gens) == 2

    g = binary_quadratic_form(0, 2, 1)
    gens = automorphism_group_generators(g)
    @test length(gens) == 2

    f = binary_quadratic_form(0, -2, 4)
    gens = automorphism_group_generators(f)
    @test length(gens) == 2

    f = binary_quadratic_form(-7, 15, 2)
    gens = automorphism_group_generators(f)
    @test length(gens) == 3
    @test all(g -> Hecke._action(f, g) == f, gens)

    f = binary_quadratic_form(-10, 8, 7)
    gens = automorphism_group_generators(f)
    @test length(gens) == 3
    @test all(g -> Hecke._action(f, g) == f, gens)

    f = binary_quadratic_form(-9, 9, 5)
    gens = automorphism_group_generators(f)
    @test length(gens) == 3
    @test all(g -> Hecke._action(f, g) == f, gens)


  end

  @testset "Misc" begin
    f = binary_quadratic_form(1, 8, -3)
    g, T = Hecke._tau(f)
    @test g == binary_quadratic_form(-1, 8, 3)
    @test g == Hecke._buchmann_vollmer_action(f, T)

    f = binary_quadratic_form(1, 8, -3)
    g, T = Hecke._rhotau(f)
    @test g == binary_quadratic_form(3, 4, -5)
    @test g == Hecke._buchmann_vollmer_action(f, T)

    f = binary_quadratic_form(1, 8, -3)
    g, T = Hecke._rho(f)
    @test g == binary_quadratic_form(-3, 4, 5)
    @test g == Hecke._buchmann_vollmer_action(f, T)
  end

  @testset "Reducible forms" begin
    f = binary_quadratic_form(1, 13, 0)
    g = binary_quadratic_form(52142, 972209, 4531809)
    fl, T = Hecke._isequivalent_reducible(f, g)
    @test fl
    @test Hecke._action(f, T) == g
    f = binary_quadratic_form(2, 13, 0)
    g = binary_quadratic_form(7, 13, 0)
    @test !is_equivalent(f, g)
    @test is_equivalent(f, g, proper = false)
    @test is_equivalent(2 * f, 2 * f)
    @test !is_equivalent(2 * f, 3 * f)
    h = binary_quadratic_form(-2, 1, 0)
    @test is_reduced(Hecke.reduction(h))

    f = binary_quadratic_form(0, -3, 1)
    @test Hecke.reduction(f) == binary_quadratic_form(1, 3, 0)
  end

  @testset "Representatives" begin
    Zx, (x, y) = ZZ["x", "y"]
    poly_to_form(f) = binary_quadratic_form(coeff(f, x^2), coeff(f, x*y), coeff(f, y^2))
    # d < 0: the reduced positive definite forms
    R = Hecke.binary_quadratic_form_representatives
    for (d, forms) in [
        (-4, [x^2 + y^2]),
        (-163, [x^2 + x*y + 41*y^2]),
        (-12, [x^2 + 3*y^2, 2*x^2 + 2*x*y + 2*y^2]),
        (-16, [x^2 + 4*y^2, 2*x^2 + 2*y^2]),
        (-63, [x^2 + x*y + 16*y^2, 2*x^2 - x*y + 8*y^2, 2*x^2 + x*y + 8*y^2,
               3*x^2 + 3*x*y + 6*y^2, 4*x^2 + x*y + 4*y^2]),
        (-23*9, [x^2 + x*y + 52*y^2, 2*x^2 - x*y + 26*y^2,
                 2*x^2 + x*y + 26*y^2, 3*x^2 + 3*x*y + 18*y^2,
                 4*x^2 - x*y + 13*y^2, 4*x^2 + x*y + 13*y^2,
                 6*x^2 - 3*x*y + 9*y^2, 6*x^2 + 3*x*y + 9*y^2,
                 8*x^2 + 7*x*y + 8*y^2])]
      @test issetequal(R(ZZ(d)), poly_to_form.(forms))
    end
    forms = [x^2 + x*y + 52*y^2, 2*x^2 - x*y + 26*y^2, 2*x^2 + x*y + 26*y^2,
             4*x^2 - x*y + 13*y^2, 4*x^2 + x*y + 13*y^2, 8*x^2 + 7*x*y + 8*y^2]
    @test issetequal(R(ZZ(-23*9), primitive = true), poly_to_form.(forms))
    @test issetequal(R(ZZ(-3)), [binary_quadratic_form(1, 1, 1)])
    f1, f2, f3 = binary_quadratic_form.([1, 2, 2], [1, 1, -1], [6, 3, 3])
    @test issetequal(R(ZZ(-23)), [f1, f2, f3])
    @test issetequal(R(ZZ(-23), proper = false), [f1, f2])
    # [BV07, Table 5.1]: every reduced form of discriminant -3 to -31
    for (d, forms) in [
        (-3, [(1, 1, 1)]), (-4, [(1, 0, 1)]), (-7, [(1, 1, 2)]),
        (-8, [(1, 0, 2)]), (-11, [(1, 1, 3)]), (-15, [(1, 1, 4), (2, 1, 2)]),
        (-19, [(1, 1, 5)]), (-20, [(1, 0, 5), (2, 2, 3)]),
        (-23, [(1, 1, 6), (2, -1, 3), (2, 1, 3)]),
        (-24, [(1, 0, 6), (2, 0, 3)]), (-28, [(1, 0, 7), (2, 2, 4)]),
        (-31, [(1, 1, 8), (2, -1, 4), (2, 1, 4)])]
      @test issetequal(R(ZZ(d)), [binary_quadratic_form(f...) for f in forms])
    end
    # the counts against the class numbers of the quadratic orders
    Qx, z = QQ[:z]
    function order_of_discriminant(d)
      K, = number_field(z^2 - d*z + (d^2 - d)//4; cached = false)
      return equation_order(K)
    end
    for d in -3:-1:-150
      is_discriminant(d) || continue
      G, = picard_group(order_of_discriminant(d))
      h = order(G)
      h2 = prod(gcd(e, 2) for e in elementary_divisors(G); init = ZZ(1))
      # the forms of content n are n times the primitive forms of d/n^2
      ns = [n for n in 1:isqrt(-d)
            if mod(d, n^2) == 0 && is_discriminant(divexact(d, n^2))]
      reps = R(ZZ(d))
      @test all(f -> is_reduced(f) && discriminant(f) == d, reps)
      @test length(reps) ==
        sum(n -> class_number(order_of_discriminant(divexact(d, n^2))), ns)
      @test length(R(ZZ(d), primitive = true)) == h
      # an improper class is a proper class together with its inverse
      @test length(R(ZZ(d), primitive = true, proper = false)) ==
        divexact(h + h2, 2)
    end
    d = ZZ(-1000003)
    @test length(R(d, primitive = true)) ==
      class_number(order_of_discriminant(d))
    for d in [0, -1, -2, -5, -6, 3]
      @test_throws ArgumentError R(ZZ(d))
    end
    d = ZZRingElem(73)
    @test length(Hecke.binary_quadratic_form_representatives(d)) ==
      length([4*x^2 + 3*x*y - 4*y^2])
    d = ZZRingElem(76)
    @test length(Hecke.binary_quadratic_form_representatives(d, primitive = true)) ==
      length([-3*x^2 + 4*x*y + 5*y^2,
            3*x^2 + 4*x*y - 5*y^2])
    d = ZZRingElem(136)
    @test length(Hecke.binary_quadratic_form_representatives(d)) ==
      length([-5*x^2 + 4*x*y + 6*y^2,
            -2*x^2 + 8*x*y + 9*y^2,
            2*x^2 + 8*x*y - 9*y^2,
            5*x^2 + 4*x*y - 6*y^2])
    @test length(Hecke.binary_quadratic_form_representatives(d, proper = false)) ==
      length([-2*x^2 + 8*x*y + 9*y^2, 2*x^2 + 8*x*y - 9*y^2, 5*x^2 + 4*x*y - 6*y^2])

    d = ZZRingElem(148)
    @test length(Hecke.binary_quadratic_form_representatives(d, proper = false, primitive = false)) ==
      length([x^2 + 12*x*y - y^2, 4*x^2 + 6*x*y - 7*y^2, 6*x^2 + 2*x*y - 6*y^2])
    @test length(Hecke.binary_quadratic_form_representatives(d, proper = false, primitive = true)) ==
      length([x^2 + 12*x*y - y^2, 4*x^2 + 6*x*y - 7*y^2])
    @test length(Hecke.binary_quadratic_form_representatives(d, proper = true, primitive = true)) ==
      length([-7*x^2 + 6*x*y + 4*y^2, x^2 + 12*x*y - y^2, 4*x^2 + 6*x*y - 7*y^2])
    @test length(Hecke.binary_quadratic_form_representatives(d, proper = true, primitive = false)) ==
      length([-7*x^2 + 6*x*y + 4*y^2,
            x^2 + 12*x*y - y^2,
            4*x^2 + 6*x*y - 7*y^2,
            6*x^2 + 2*x*y - 6*y^2])
    # (10^2, proper = false, primitive = false)
    #        [-4*x^2 + 10*x*y,
    #         -3*x^2 + 10*x*y,
    #         -2*x^2 + 10*x*y,
    #         -x^2 + 10*x*y,
    #         10*x*y,
    #         x^2 + 10*x*y,
    #         2*x^2 + 10*x*y,
    #         5*x^2 + 10*x*y]
    #
    # (10^2, proper = false, primitive = true)
    #        [-3*x^2 + 10*x*y, -x^2 + 10*x*y, x^2 + 10*x*y]
    # (10^2, proper = true, primitive = true)
    #        [-3*x^2 + 10*x*y, -x^2 + 10*x*y, x^2 + 10*x*y, 3*x^2 + 10*x*y]
    # (10^2, proper = true, primitive = false)
    #        [-4*x^2 + 10*x*y,
    #         -3*x^2 + 10*x*y,
    #         -2*x^2 + 10*x*y,
    #         -x^2 + 10*x*y,
    #         10*x*y,
    #         x^2 + 10*x*y,
    #         2*x^2 + 10*x*y,
    #         3*x^2 + 10*x*y,
    #         4*x^2 + 10*x*y,
    #         5*x^2 + 10*x*y]
  end

  @testset "Printing" begin
    q = binary_quadratic_form(1, 2, 3)
    K, a = cyclotomic_field(4)
    q1 = binary_quadratic_form(K, K(3), a, K(0))
    q2 = binary_quadratic_form(0, 1, 0)
    @test sprint(show, q) isa String
    @test sprint(show,"text/plain" , q) isa String
    @test sprint(show, q1) isa String
    @test sprint(show,"text/plain" , q1) isa String
    @test sprint(show, q2) isa String
    @test sprint(show,"text/plain" , q2) isa String
  end
end

@testset "Basic operations and error paths" begin
  # coefficient access, arithmetic, printing and documented errors
  f = binary_quadratic_form(1, 2, 3)
  @test base_ring_type(typeof(f)) === typeof(base_ring(f))
  @test [f[i] for i in 1:3] == ZZ.([1, 2, 3])
  @test_throws ErrorException f[0]
  @test_throws ErrorException f[4]
  @test ZZ(3) * f == binary_quadratic_form(3, 6, 9)
  @test 3 * f == ZZ(3) * f
  @test discriminant(3 * f) == 9 * discriminant(f)
  @test -f == binary_quadratic_form(-1, -2, -3)
  @test discriminant(-f) == discriminant(f)
  @test conjugate(f) == binary_quadratic_form(1, -2, 3)
  @test conjugate(conjugate(f)) == f
  @test !iszero(f)
  @test iszero(binary_quadratic_form(0, 0, 0))
  @test f != binary_quadratic_form(QQ, QQ(1), QQ(2), QQ(3))

  @test sprint(show, f) == "Binary quadratic form over ZZ: x^2 + 2*x*y + 3*y^2"
  @test sprint(show, f; context = :supercompact => true) ==
        "Binary quadratic form"
  g = binary_quadratic_form(2, 0, 1)
  @test sprint(show, g) == "Binary quadratic form over ZZ: 2*x^2 + y^2"
  @test sprint(show, MIME"text/plain"(), g) ==
        "Binary quadratic form\n  over integer ring\nwith equation 2*x^2 + y^2"

  # forms of different discriminants cannot be composed
  @test discriminant(f) != discriminant(binary_quadratic_form(1, 0, 1))
  @test_throws ErrorException compose(f, binary_quadratic_form(1, 0, 1))
  # 3 is not a discriminant, 4 is not a prime
  @test_throws ErrorException prime_form(ZZ(3), ZZ(2))
  @test_throws ArgumentError prime_form(ZZ(-23), ZZ(4))
  # cycles exist only for reduced indefinite forms of non-square discriminant
  @test is_reduced(binary_quadratic_form(1, 3, 0))
  @test_throws "Not implemented" cycle(binary_quadratic_form(1, 3, 0))
  @test_throws ArgumentError cycle(binary_quadratic_form(1, 1, 1))
  @test_throws ArgumentError cycle(binary_quadratic_form(1, 0, -7))
end

@testset "Equivalence of definite forms and local equivalence" begin
  # positive and negative definite forms are never equivalent
  f = binary_quadratic_form(1, 0, 5)
  @test !is_equivalent(-f, f)
  @test !is_equivalent(-f, f; proper = false)
  @test !is_equivalent(f, -f; proper = false)
  # the two classes of discriminant -20 are not equivalent, also when negated
  g = binary_quadratic_form(2, 2, 3)
  @test discriminant(f) == discriminant(g)
  @test !is_equivalent(-f, -g; proper = false)
  # a negative definite form is improperly equivalent to its conjugate
  h = binary_quadratic_form(-2, 1, -3)
  @test !is_equivalent(h, conjugate(h))
  @test is_equivalent(h, conjugate(h); proper = false)

  # reducible forms [a, 5, 0] are classified by a mod 5, improperly by
  # a and its inverse mod 5
  f1 = binary_quadratic_form(1, 5, 0)
  f2 = binary_quadratic_form(2, 5, 0)
  f3 = binary_quadratic_form(3, 5, 0)
  @test !is_equivalent(f1, f2)
  @test !is_equivalent(f1, f2; proper = false)
  @test !is_equivalent(f2, f3)
  @test is_equivalent(f2, f3; proper = false)
  # equal discriminant, but different content
  @test !is_equivalent(binary_quadratic_form(2, 6, 0),
                       binary_quadratic_form(1, 6, 0))

  # discriminant -20: two genera of one class each
  @test !is_locally_isometric(f, g)
  @test is_locally_isometric(f, binary_quadratic_form(6, 2, 1))
  # discriminant -56: two genera of two classes each
  @test is_locally_isometric(binary_quadratic_form(1, 0, 14),
                             binary_quadratic_form(2, 0, 7))
  @test !is_locally_isometric(binary_quadratic_form(1, 0, 14),
                              binary_quadratic_form(3, 2, 5))
  @test !is_locally_isometric(f, binary_quadratic_form(1, 0, 6))
end

@testset "Reduction with transformation" begin
  # the reduced form is the image of f under the returned transformation
  for (a, b, c) in [(5, 3, 7), (-3, 1, -4), (3, 11, 2), (1, 7, -3),
                    (2, 5, 0), (3, 7, 2), (0, 3, 5)]
    f = binary_quadratic_form(a, b, c)
    g, T = Hecke.reduction_with_transformation(f)
    @test is_reduced(g)
    @test discriminant(g) == discriminant(f)
    @test abs(det(T)) == 1
    @test Hecke.reduction(f) == g
    for (u, v) in [(1, 0), (0, 1), (1, 1), (2, -3)]
      @test g(u, v) == f(T[1, 1] * u + T[1, 2] * v, T[2, 1] * u + T[2, 2] * v)
    end
  end
  # scalar multiplication of forms over QQ
  f = binary_quadratic_form(QQ, QQ(1), QQ(2), QQ(3))
  @test QQ(1//2) * f == binary_quadratic_form(QQ, QQ(1//2), QQ(1), QQ(3//2))
end
