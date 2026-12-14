@testset "Periods of elliptic curves" begin

  @testset "Real Period" begin
    C = AcbField(10)
    R = ArbField(10)

    # 37.a1: real period and faltings height are taked from LMFDB
    E = elliptic_curve([0, 0, 1, -1, 0])
    w1 = @inferred real_period(E, 10)
    @test overlaps(2*w1, R("5.9869172924639192596640199589"))
    fh = @inferred faltings_height(E, 10)
    @test overlaps(fh, R("-0.99654220763736714794656344357"))
    sfh = @inferred stable_faltings_height(E, 10)
    @test overlaps(sfh, R("-0.99654220763736714794656344357"))

    # 25350.a1: real period and faltings height are taked from LMFDB
    E = elliptic_curve([1, 1, 0, 40050, 7557750])
    w1 = @inferred real_period(E, 10)
    @test overlaps(w1, R("0.26634516849221928087563054745"))
    fh = @inferred faltings_height(E, 10)
    @test overlaps(fh, R("1.8405758892082154457444586921"))
    sfh = @inferred stable_faltings_height(E, 10)
    @test overlaps(sfh, R("-1.0764687834250509925751024355"))

    # 32.a3: real period and faltings height are taked from LMFDB
    E = elliptic_curve([0, 0, 0, -1, 0])
    w1 = @inferred real_period(E, 10)
    @test overlaps(2*w1, R("5.2441151085842396209296791798"))
    fh = @inferred faltings_height(E, 10)
    @test overlaps(fh, R("-0.96395933563153686354365902258"))
    sfh = @inferred stable_faltings_height(E, 10)
    @test overlaps(sfh, R("-1.3105329259115095182522750833"))
    # has CM by Z[i]
    L = @inferred periods(E, 10)
    @test overlaps(2*L[1][1], C("5.2441151085842396209296791798", "0"))
    @test overlaps(2*L[1][2], C("0", "5.2441151085842396209296791798"))
  end

  @testset "Periods" begin
    K, a = quadratic_field(-5)
    E = elliptic_curve(K, [1-a, a-4, 1, 0, 2])
    L = @inferred periods(E, 200)
    C = AcbField(100)
    R = ArbField(100)

    @test contains(C("1.4957398230317969764826659918696261470051680292263", "-1.7172974258712736251613758310814298445068197815882"), L[1][1])
    @test contains(C("1.4432185402614538932714036971746453808628921690048", "0.13590523293148654948722413951015999464720046993453"), L[1][2])

    @test contains(C("1.4957398230317969764826659918696261470051680292263", "1.7172974258712736251613758310814298445068197815882"), L[2][1])
    @test contains(C("-1.4432185402614538932714036971746453808628921690048", "0.13590523293148654948722413951015999464720046993453"), L[2][2])

    K, a = quadratic_field(7)
    E = elliptic_curve(K, [1, a, 3, a+7, -2])
    L = @inferred periods(E, 200)

    @test contains(C("2.7629221426067257179910708730994041505062373525092", "0"), L[1][1])
    @test contains(C("-1.3814610713033628589955354365497020752531186762546", "1.0723061100392989886753176174505371703784396785786"), L[1][2])
    @test contains(C("1.8732151552347948762918104229736927352409220860319", "0"), L[2][1])
    @test contains(C("-0.93660757761739743814590521148684636762046104301596", "1.1499337130709974851637683595038472294320843580688"), L[2][2])

    E = elliptic_curve([0, -6, 0, 11, -6])
    L = @inferred periods(E, 200)

    @test contains(C("2.6220575542921198104648395898911194136827549514316", "0"), L[1][1])
    @test contains(C("0", "2.6220575542921198104648395898911194136827549514316"), L[1][2])


    @test contains(R("2.6220575542921198104648395898911194136827549514316"), @inferred real_period(E))
  end
  @testset "Faltings height" begin
    R = ArbField(100)
    E = elliptic_curve([0, -6, 0, 11, -6])
    @test contains(R("-1.3105329259115095182522750833047286679516075894"), @inferred stable_faltings_height(E))
    @test contains(R("-0.9639593356315368635436590225756403839138575222"), @inferred faltings_height(E))
  end
end
