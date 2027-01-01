@testset "Classical" begin
  Zxy, (x, y) = ZZ["x", "y"]
  p = @inferred classical_modular_polynomial(1)
  @test base_ring(p) == ZZ
  @test p(x, y) == x + y
  # test caching
  p = @inferred classical_modular_polynomial(1)
  @test base_ring(p) == ZZ
  @test p(x, y) == x + y

  p = @inferred classical_modular_polynomial(2)
  @test base_ring(p) == ZZ
  @test p(x, y) == x^3 - x^2*y^2 + 1488*x^2*y - 162000*x^2 + 1488*x*y^2 + 40773375*x*y + 8748000000*x + y^3 - 162000*y^2 + 8748000000*y - 157464000000000

  p = @inferred classical_modular_polynomial(25)
  @test constant_coefficient(p) == 14386245985272883324015703111660587192675726207106874718351335853206325654615424338254825121125498589319271599569067149492491688571248840175657900729489337202694836796781744548654922311933270371526939116126423746856625240926636499707485146768291922848003590590567564246007279019912714416725791203246166108581436154959822182988259800760898050588672000
  @test total_degree.(classical_modular_polynomial.(1:12)) == [1, 4, 6, 9, 10, 18, 14, 20, 20, 30, 22, 38]

  p = @inferred classical_modular_polynomial(Zxy, 1)
  @test parent(p) === Zxy

  Fxy, (x, y) = GF(2)["x", "y"]
  p = @inferred classical_modular_polynomial(Fxy, 1)
  @test parent(p) === Fxy

  F = GF(13)
  E = elliptic_curve_from_j_invariant(F(1))
  E = elliptic_curve(F, [1, 0, 0, 8, 6])
  Fx, x = F["x"]
  g = x^18 + 11*x^16 + 7*x^15 + 6*x^13 + x^12 + 9*x^11 + 12*x^10 + 8*x^9 + 3*x^8 + 4*x^7 + 4*x^6 + 5*x^5 + 7*x^4 + 3*x^3 + 8*x^2 + 6*x + 5
  i = isogeny_from_kernel(E, g)
  EE = codomain(i)
  @test degree(i) == 37
  classical_modular_polynomial(37)(j_invariant(E), j_invariant(EE))

  @test_throws ArgumentError classical_modular_polynomial(-1)
  @test_throws ArgumentError classical_modular_polynomial(0)
  @test_throws ArgumentError classical_modular_polynomial(60)
  @test_throws ArgumentError classical_modular_polynomial(121)
  @test_throws ArgumentError classical_modular_polynomial(typemax(Int))
  # the order search fails at once: at 6810301 no candidate qualifies, at
  # 2^61 - 1 no |D| keeps the primes up to typemax(Int)
  for n in (6810301, 2^61 - 1)
    @test_throws ArgumentError classical_modular_polynomial(n)
    @test_throws "exhausted its candidates" classical_modular_polynomial(n)
  end
  e = try classical_modular_polynomial(6810301) catch e; e end
  @test !occursin("|D| <=", e.msg)
  @test_throws "with |D| <= 0" classical_modular_polynomial(2^61 - 1)
  for R in (polynomial_ring(ZZ, [:x])[1], ZZ["x", "y", "z"][1]), n in (3, 61)
    @test_throws ArgumentError classical_modular_polynomial(R, n)
  end
end

@testset "Explicit CRT" begin
  # Integers recovered modulo m from their residues, for numbers of primes on
  # both sides of a power of 2, small primes and primes just below
  # typemax(Int), and the largest |c| allowed, next to M/4, where the rounding
  # is tightest; the residues modulo each prime are asked for once.
  large = Int[]
  q = ZZ(typemax(Int)) + 1
  while length(large) < 65
    q -= 1
    is_prime(q) && push!(large, Int(q))
  end
  small = [Int(p) for p in PrimesSet(5, 400)]
  for ps in ([5], [2, 3, 5, 7, 11], small[1:63], small[1:64], small[1:65],
             large[1:1], large[1:2], large[1:63], large[1:65])
    M = prod(ZZ, ps)
    b = div(M - 1, 4)
    c = [ZZ(0); [s * max(b - i, ZZ(0)) for i in 0:20 for s in (1, -1)];
         [rand(-b:b) for _ in 1:20]; b >= 1 ? ZZRingElem[1, -1] : []]
    for m in ZZRingElem[1, 2, 1000003, ZZ(2)^200 + 1, ps[1]]
      calls = Int[]
      residues(i) = (push!(calls, i); Int[mod(x, ps[i]) for x in c])
      @test Hecke._explicit_crt(residues, ps, m, length(c)) == mod.(c, m)
      @test calls == eachindex(ps)
    end
  end
  c = ZZRingElem[-1, 0, 1]
  @inferred Hecke._explicit_crt(i -> Int[mod(x, small[i]) for x in c],
                                small, ZZ(7), 3)
  @test_throws AssertionError Hecke._explicit_crt(i -> Int[], Int[], ZZ(7), 1)
end

@testset "Classical, prime levels above 59" begin
  # The algorithm of Broker-Lauter-Sutherland for prime levels above 59:
  # against the database below 60, over Z and modulo m by the explicit CRT,
  # for the order the search finds and for orders of each kind of
  # presentation and of conductor; at level 61, the properties of Cox,
  # Theorem 11.18, and isogenies.
  for ell in (3, 5, 7, 11, 13, 17)
    phi = classical_modular_polynomial(ell)
    c = [coeff(phi, [a, b]) for a in 0:(ell + 1) for b in 0:a]
    ord = Hecke._modular_polynomial_order(ell)
    ps = Hecke._modular_polynomial_crt_primes(ell, ord.D)
    @test Hecke._modular_polynomial_coefficients(ell, ord, ps) == c
    for m in (2, 3, ell, 6, 61 * 7, 1000003, next_prime(ZZ(2)^64), ZZ(2)^70)
      @test Hecke._modular_polynomial_coefficients_mod(ell, ord, ps, ZZ(m)) ==
            mod.(c, m)
    end
    for R in (GF(1000003), GF(7, 2), residue_ring(ZZ, 6)[1],
              residue_ring(ZZ, 1)[1])
      S, _ = polynomial_ring(R, [:x, :y])
      @test Hecke._classical_modular_polynomial_crt(S, ell) ==
            classical_modular_polynomial(S, ell)
    end
  end

  # (ell, D0, u, h, cl(O) split, cl(R) split): conductors 1, a prime ramified,
  # inert or split in K, and its square or cube (descents of depth 1 to 3)
  for (ell, D0, u, h, sO, sR) in ((3, -95, 1, 8, false, true),
                                (3, -119, 1, 10, true, true),
                                (5, -39, 3, 12, false, true),
                                (7, -31, 3, 12, false, true),
                                (7, -31, 5, 12, false, true),
                                (3, -47, 7, 30, true, true),
                                (7, -31, 25, 60, false, true),
                                (11, -7, 49, 49, false, false),
                                (11, -7, 27, 36, false, true))
    phi = classical_modular_polynomial(ell)
    c = [coeff(phi, [a, b]) for a in 0:(ell + 1) for b in 0:a]
    ord = Hecke._modular_polynomial_order_presentation(ell, D0, u, h)
    @test (ord.PO.g1 !== nothing, ord.PR.g1 !== nothing) == (sO, sR)
    ps = Hecke._modular_polynomial_crt_primes(ell, ord.D)
    @test Hecke._modular_polynomial_coefficients(ell, ord, ps) == c
    @test Hecke._modular_polynomial_coefficients_mod(ell, ord, ps,
                                                     ZZ(1000003)) ==
          mod.(c, 1000003)
  end

  # the descent from a root of H_{O_K} gives a root of H_O, also for
  # conductors with two primes, which no order above has
  Zx, _ = ZZ["x"]
  for (ell, D0, u) in ((7, -31, 15), (7, -31, 45), (11, -39, 35))
    D = u^2 * D0
    p, _ = first(Hecke._modular_polynomial_crt_primes(ell, D))
    F = Native.GF(p)
    Fx, _ = polynomial_ring(F, :X)
    T = Dict(q => change_base_ring(F, Hecke._modular_polynomial_table(q))
             for (q, _) in factor(u))
    HK = map_coefficients(F, hilbert_class_polynomial(D0, Zx); parent = Fx)
    j = Hecke._descend_to_order(Fx, T, first(roots(HK)), u)
    HO = map_coefficients(F, hilbert_class_polynomial(D, Zx); parent = Fx)
    @test iszero(HO(j))
  end

  # the primes use several v in 4p = t^2 - v^2 ell^2 D
  ord = Hecke._modular_polynomial_order(13)
  ps = Hecke._modular_polynomial_crt_primes(13, ord.D)
  vs = [isqrt(div(t^2 - 4 * p, 13^2 * ord.D)) for (p, t) in ps]
  @test length(unique(vs)) > 1

  # the height bound holds for the database, and the primes stop at the
  # first sum of logarithms above the bound plus 2 log 2 (at 383, one prime
  # before B + log 4 + 1 does)
  for ell in (3, 13, 59, 383)
    B = Hecke._modular_polynomial_height_bound(ell)
    R = parent(B)
    if ell <= 59
      phi = classical_modular_polynomial(ell)
      @test all(log(R(abs(c))) < B for c in coefficients(phi))
    end
    D = Hecke._modular_polynomial_order(ell).D
    ps = Hecke._modular_polynomial_crt_primes(ell, D)
    s = [log(R(p)) for (p, _) in ps]
    @test sum(s) > B + log(R(4)) && !(sum(s[1:(end - 1)]) > B + log(R(4)))
  end

  # the order of least h(O), then least |D|, of the family of BLS12,
  # Section 6.6
  ord = Hecke._modular_polynomial_order(61)
  @test (ord.h, ord.D0, ord.u, ord.ell1,
         Hecke._class_group_subgroup_order(ord.PO)) == (70, -119, 7, 17, 70)

  # level 521, where no order of the family has class groups generated by
  # [2] and [ell1], so the walk uses the subgroups they generate: Phi_521
  # modulo its first CRT prime p, specialised at j, against the coefficients
  # of Phi_521(j, Y) mod p (constant term first), computed independently
  ord = Hecke._modular_polynomial_order(521)
  @test (ord.D0, ord.u, ord.ell1, ord.h,
         Hecke._class_group_subgroup_order(ord.PO)) == (-3903, 43, 3, 1092, 546)
  p, t = first(Hecke._modular_polynomial_crt_primes(521, ord.D))
  @test (p, t) == (1958894148727, -1040)
  HK, tables = Hecke._modular_polynomial_crt_setup(ord)
  tri = Hecke._modular_polynomial_mod_p(521, ord, HK, tables, p, t)
  F = GF(p)
  Fxy, _ = polynomial_ring(F, [:x, :y])
  phi = Hecke._symmetric_from_triangle(Fxy, 521, ZZ.(tri))
  Fy, Y = polynomial_ring(F, :Y)
  c = [
    1817857465527, 1772928707962, 354464380504, 1619033898167, 1344778231029,
    877862198063, 266260787536, 1852517047950, 432922836216, 1147195020528,
    1225981840867, 1879629306243, 1660974772847, 694852203721, 854587961405,
    213338710125, 1534865369476, 928503126429, 1178722128305, 141514285663,
    665125877547, 598406618372, 1013267184834, 1329583238660, 1142362754168,
    641253359548, 270838091249, 833477829680, 394779827429, 216997290268,
    1580198240654, 238126505252, 686174218990, 1192010355024, 355733238835,
    1800937395047, 594430273566, 376859354843, 123464265774, 1531589431754,
    1815561838669, 245972394150, 826748684989, 1694811708845, 1854175048633,
    770547505730, 81137272247, 39564923877, 1282383326965, 186807537305,
    1571180794894, 564897381705, 678940714142, 1332674586769, 1516456028076,
    1769693926862, 200953334896, 455098455747, 1348527679310, 223948328498,
    988797293596, 159468834211, 1742170470219, 77003743556, 497472409765,
    716595691611, 216095733483, 887400355353, 438034223775, 989542941304,
    417882891181, 1878284733462, 443418004042, 1850089613844, 413450305289,
    296620238543, 1290991278609, 265626882396, 376661377851, 1800488141853,
    1250906840505, 856751687343, 711955386606, 1303492591772, 651819179204,
    1196200364176, 899509388826, 427219688504, 42604139975, 1237958882832,
    619169042608, 963504613252, 573783444096, 236953758243, 1665654109374,
    1002315515813, 696223332590, 639187286710, 1758391213769, 1492391451126,
    779634868223, 1355356659831, 1459161033535, 1904400322077, 1455952048874,
    1102572820021, 1492247323234, 1629477524547, 454012192487, 1428808950534,
    224365732776, 837340076320, 284339710655, 1328343326989, 908482610472,
    129774986064, 916409867449, 1958847343584, 866206538393, 789916808094,
    1512134314863, 1861602483065, 1914532844460, 1061367505314, 1679807636120,
    118661918299, 931144280648, 508836215585, 1480113922007, 1391313644361,
    1034239931796, 1464167178549, 1199977840261, 104111188188, 695492427621,
    715644678328, 362463042596, 1887755886538, 1530164054454, 1499324522683,
    500329883372, 1326924379225, 1308131168850, 1597279522796, 1655383062874,
    239522562050, 1565749965512, 897918812666, 390506042315, 1460107118654,
    326359688733, 258973318608, 1817911507407, 217771999664, 1429608506718,
    622701626989, 325480370870, 35099737553, 1087336123466, 1256854606365,
    1596459146384, 475914423395, 1728532906485, 906141477654, 1602853744719,
    5858788851, 203134866057, 1025361608849, 293835792644, 118568223548,
    1155184534501, 611860117385, 77033319179, 1690400940543, 512206693452,
    542285577796, 382396400437, 1137442535086, 1351238833786, 705056707171,
    1954213062458, 1147636564763, 1529202511896, 729252529870, 1655407312595,
    1742124460788, 1163841242695, 1120687962782, 1306620461628, 1921209524232,
    1947986052920, 488714900277, 741752672963, 707126334680, 906199180474,
    737458581861, 569145250412, 821603492289, 181301925537, 1225282631340,
    852096470689, 1504001737101, 365171436689, 1105204059537, 31172518384,
    400656576348, 915574876315, 355986989415, 402800463385, 1768527557697,
    177612796469, 1881177177513, 733706119511, 692557918639, 625031762753,
    858301814591, 902918502127, 1495575577506, 1336923804532, 959706658437,
    554819740247, 1610034181029, 1884053538092, 164352870552, 363320644705,
    441123431876, 1595921777802, 771877942796, 485550600940, 609913137089,
    1089707497522, 450216427613, 1327647412306, 421569698191, 206903140864,
    1939372893778, 1539192043179, 242152664342, 1307295491590, 870051274039,
    654040742648, 1245144615913, 1122906178856, 1800884278345, 116644538983,
    1233497045634, 1653871538447, 320913276366, 341958599169, 1560108674829,
    1515788110238, 396903952401, 273190932277, 1905758378658, 1735501859070,
    706002397243, 927962174195, 160621380648, 431585935054, 1182754602038,
    949043145131, 17407753382, 1868183115994, 1231457511740, 389004912312,
    363407040221, 561563231882, 100699215128, 1378363403422, 683438022951,
    156159570443, 1507816134585, 1621023600300, 530654277610, 520713919779,
    1063018497554, 1015735293110, 1919846440853, 324641952999, 345815611082,
    187618522183, 1868014258508, 1722029441367, 671783632099, 453949039860,
    788136809101, 1384126947303, 1011596839320, 346565731549, 956335166844,
    1071031714399, 1546895111010, 285070001378, 137374796871, 1134768082081,
    1932889898186, 1316210649101, 1192619996777, 1519856001063, 1797289421994,
    256840398534, 402431420204, 923653237182, 30210036295, 1078773747856,
    1101338022787, 1226618379623, 1682865926842, 350349941735, 1341854286594,
    1057730914761, 495495682472, 175257920719, 54244639691, 1789087722100,
    1304646593729, 1478123746240, 391010320896, 111892885651, 1488022070882,
    1520916015650, 626225113915, 543678537613, 717418449038, 988324962888,
    1459218395545, 1516415659193, 781250124784, 319085963531, 1708475117787,
    26443450154, 1063661471540, 853125144129, 404244869933, 1322186344997,
    1367849237833, 1737968278532, 641010790784, 229127179756, 216563054820,
    32966386992, 1366208705685, 1237750377400, 1825015481522, 1157718159770,
    729663104339, 1936180794565, 355668282269, 1626300294311, 1853407379710,
    790299008942, 1076109521467, 1781679516521, 1585941180696, 527279210733,
    661904350185, 1590884309078, 405342447825, 1124082791371, 1082300297815,
    315842809098, 1067408724347, 378352723331, 1826645872627, 1751660746216,
    297762393528, 1111087850035, 1378237017693, 513625939196, 1372322375257,
    355968305540, 200700361034, 1179534770274, 551243428392, 528450043993,
    658969989197, 834428544513, 859381374176, 61539708335, 726877704604,
    1648661032051, 1786992203824, 1690326904497, 1430712046024, 1689775637507,
    836431487413, 629544341152, 291298352136, 1884266124542, 436556834469,
    942884599181, 186417945743, 1598440074994, 961447151109, 576286076827,
    574050792728, 983302143138, 810402472199, 175905348158, 399606665285,
    1154924748095, 1562878246764, 277370333396, 873634294616, 551305011851,
    1245236614960, 1089240651033, 1881858638577, 126468503926, 52022007068,
    420596845919, 577838023539, 276475209098, 1155009474023, 266396223856,
    1083482116013, 1247327620213, 1742350656355, 291351465780, 1442693365984,
    36455275962, 1467714582495, 1784148634231, 568893094383, 1379987604833,
    1545529340861, 1675790607188, 618872489367, 964677561706, 1087070659953,
    1806774681233, 1774431456050, 1071349234342, 969257874362, 1515302380723,
    943768122159, 789448614737, 1412934666704, 97105039861, 464879507807,
    124643879639, 645631282946, 785852868104, 1780101767583, 1112187951627,
    1163960970420, 1589102602214, 481072188333, 1554298985106, 340707235558,
    46539729087, 1267942170481, 1094369685749, 212012138199, 1957695335618,
    1646612370329, 370589769612, 986909191502, 1317029590597, 651417634743,
    1768251901318, 484334406204, 446695215832, 586372826735, 1558938099601,
    582770623233, 1859568541663, 1400807972795, 85926471895, 463085852501,
    1901326043109, 236431232055, 768182304302, 704421884378, 1487823849783,
    608323777362, 1294508934997, 1129035599758, 1321732085415, 596016397598,
    1890234755517, 736245379566, 1319507755581, 1616071629407, 305018117942,
    550284009897, 1456070902249, 1392259171983, 1068946651559, 1486698374473,
    148181333218, 630412919689, 1612543807647, 198188202841, 1824446427396,
    1043899068665, 522795623272, 755321160819, 1088522018757, 12676149690,
    192798268489, 1311664505679, 1937315844367, 1214831939446, 213686685574,
    868697736058, 595000157033, 1282695469595, 1800136491325, 557804003741,
    75773390843, 1314728043832, 681244982558, 404815118129, 1218075828584,
    774186957550, 305899517957, 1206660195408, 85131114362, 558250129594,
    1406223504886, 927395043169, 1]
  @test evaluate(phi, [Fy(F(431084153200)), Y]) == Fy(F.(c))

  # no candidate order qualifies at 6810301
  @test_throws ArgumentError Hecke._modular_polynomial_order(6810301)

  F = Native.GF(1009)
  Fx, _ = polynomial_ring(F, :X)
  T = change_base_ring(F, Hecke._modular_polynomial_table(5))
  j = F(17)
  @test Hecke._modular_polynomial_at(Fx, T, j) ==
        Fx([sum(T[a, b] * j^(b - 1) for b in 1:7) for a in 1:7])

  # the shared interpolation tree, against interpolation column by column
  nodes = F.(1:9)
  A = UInt[mod(7 * i + 13 * k^2, 1009) for i in 1:9, k in 1:4]
  B = Hecke._interpolate_columns(F, nodes, A)
  for k in 1:4
    f = interpolate(Fx, nodes, F.(A[:, k]))
    @test B[:, k] == [UInt(lift(coeff(f, b))) for b in 0:8]
  end

  ell = 61
  f = @inferred classical_modular_polynomial(ell)
  @test parent(f) === Hecke.Globals.Zxy
  @test classical_modular_polynomial(ell) === f
  x, y = gens(parent(f))
  @test f == evaluate(f, [y, x])
  @test degree(f, 1) == ell + 1 && coeff(f, [ell + 1, 0]) == 1
  @test total_degree(f) == 2 * ell
  Zt, t = ZZ["t"]
  @test abs(leading_coefficient(evaluate(f, [t, t]))) == 1
  Fl = GF(ell)
  Sl, (u, v) = polynomial_ring(Fl, [:x, :y])
  @test map_coefficients(Fl, f; parent = Sl) == (u^ell - v) * (u - v^ell)

  F = GF(1009)
  S, _ = polynomial_ring(F, [:x, :y])
  g = @inferred classical_modular_polynomial(S, ell)
  @test parent(g) === S
  @test classical_modular_polynomial(S, ell) === g
  @test g == map_coefficients(F, f; parent = S)
  Random.seed!(1)
  @test Hecke._classical_modular_polynomial_crt(S, ell) == g
  SQ, _ = polynomial_ring(QQ, [:x, :y])
  @test classical_modular_polynomial(SQ, ell) ==
        map_coefficients(QQ, f; parent = SQ)

  # an ell-isogeny over F_1009, by Kohel's formulas and by Velu's of BLS12;
  # E has 976 = 16 * 61 points
  E = elliptic_curve(F, [1, 4])
  P = 16 * rand(E)
  while is_infinite(P)
    P = 16 * rand(E)
  end
  @test is_infinite(ell * P)
  Fz, z = F["z"]
  psi = prod(z - (k * P)[1] for k in 1:div(ell - 1, 2))
  EE = codomain(isogeny_from_kernel(E, psi))
  @test iszero(evaluate(g, [j_invariant(E), j_invariant(EE)]))
  A, B = a_invariants(E)[4], a_invariants(E)[5]
  A1, B1 = Hecke._velu_codomain(A, B, P, ell)
  @test Hecke._short_weierstrass_j_invariant(A1, B1) == j_invariant(EE)

  # every CRT prime would exceed typemax(Int)
  @test_throws ArgumentError Hecke._modular_polynomial_crt_primes(2^31 - 1,
                                                                  -3359)
end

@testset "Atkin" begin
  Zxy, (x, y) = ZZ["x", "y"]
  p = @inferred atkin_modular_polynomial(2)
  @test base_ring(p) == ZZ
  @test p(x, y) == x^3 - x^2*y + 744*x^2 - x*y + 184512*x + y^2 + 7256*y + 15252992
  # test caching
  p = @inferred atkin_modular_polynomial(2)
  @test base_ring(p) == ZZ
  @test p(x, y) == x^3 - x^2*y + 744*x^2 - x*y + 184512*x + y^2 + 7256*y + 15252992

  p = @inferred atkin_modular_polynomial(23)
  @test constant_coefficient(p) == 1073741824
  p = @inferred atkin_modular_polynomial(223)
  @test constant_coefficient(p) == 15152690493256589832960153283553072259220674788850853681254083433291324627559120896000000000000

  @test total_degree.(atkin_modular_polynomial.([2, 3, 5, 7, 11, 13])) == [3, 4, 6, 8, 12, 14]

  p = @inferred atkin_modular_polynomial(Zxy, 2)
  @test parent(p) === Zxy

  Fxy, (x, y) = GF(2)["x", "y"]
  p = @inferred atkin_modular_polynomial(Fxy, 2)
  @test parent(p) === Fxy

  @test_throws ArgumentError atkin_modular_polynomial(-1)
  @test_throws ArgumentError atkin_modular_polynomial(0)
  @test_throws ArgumentError atkin_modular_polynomial(60)
  @test_throws ArgumentError atkin_modular_polynomial(1)
  @test_throws ArgumentError atkin_modular_polynomial(401)
end
