@testset "Database" begin
  DB = Hecke.lattice_database()
  L = lattice(DB, 1)
  @assert L isa ZZLat

  # Printing, names, indices and stored data of the lattice database; the
  # stored group order agrees with the computed one.
  @test sprint(show, DB) == "Nebe-Sloan database of lattices (rank limit = 40)"
  @test sprint(show, DB; context = :supercompact => true) ==
        "Integer lattices database"
  s = sprint(show, MIME"text/plain"(), DB)
  @test startswith(s, "Definite integer lattices of rank <= 40\n")
  @test endswith(s, "Number of lattices: $(number_of_lattices(DB))")
  @test number_of_lattices(DB) == sum(r -> number_of_lattices(DB, r), 1:40)
  @test lattice_name(DB, 1) == lattice_name(DB, 1, 1) == "A1"
  k = number_of_lattices(DB, 1)
  @test lattice_name(DB, k + 1) == lattice_name(DB, 2, 1) == "A2"
  L = lattice(DB, k + 1)
  @test L == lattice(DB, 2, 1)
  @test rank(L) == 2
  @test lattice_automorphism_group_order(DB, k + 1) ==
        lattice_automorphism_group_order(DB, 2, 1) ==
        automorphism_group_order(L) == 12
  @test_throws ErrorException lattice(DB, 0)
  @test_throws ErrorException lattice(DB, 2, 0)
  @test_throws ErrorException lattice(DB, 2, number_of_lattices(DB, 2) + 1)
  @test_throws ErrorException lattice(DB, 0, 1)
  @test_throws ErrorException lattice_name(DB, -1)
  @test_throws ErrorException lattice_name(DB, number_of_lattices(DB) + 1)
  @test_throws ErrorException lattice_automorphism_group_order(DB, 41, 1)
  @test_throws ErrorException number_of_lattices(DB, 0)
  @test_throws ErrorException number_of_lattices(DB, 41)

  DB = Hecke.quadratic_lattice_database()
  L = lattice(DB, 1)
  @assert L isa QuadLat

  DB = Hecke.hermitian_lattice_database()
  L = lattice(DB, 1)
  @assert L isa HermLat
end

@testset "Lattice database from a file" begin
  # A database read from a file: basis matrices are taken with respect to
  # the stored ambient form.
  mktempdir() do dir
    path = joinpath(dir, "data")
    write(path, """
      [[(name = "A1", rank = 1, deg = 1, amb = [2//1], basis_mat = [1//1],
         min = 2, aut = 2, kissing = 2)],
       [(name = "A2", rank = 2, deg = 2, amb = [2//1, -1//1, -1//1, 2//1],
         basis_mat = [1//1, 0//1, 0//1, 1//1], min = 2, aut = 12,
         kissing = 6),
        (name = "half", rank = 2, deg = 2, amb = [1//1, 0//1, 0//1, 1//1],
         basis_mat = [1//2, 0//1, 0//1, 1//1], min = 1, aut = 4,
         kissing = 2)]]
      """)
    DB = lattice_database(path)
    @test sprint(show, DB) == "Nebe-Sloan database of lattices (rank limit = 2)"
    @test number_of_lattices(DB) == 3
    @test [lattice_name(DB, i) for i in 1:3] == ["A1", "A2", "half"]
    @test gram_matrix(lattice(DB, 3)) == QQ[1//4 0; 0 1]
    @test all(automorphism_group_order(lattice(DB, i)) ==
              lattice_automorphism_group_order(DB, i) for i in 1:3)
    @test_throws ErrorException lattice(DB, 3, 1)
  end
end

@testset "Quadratic and hermitian lattice databases" begin
  # Printing, size and class numbers of the bundled databases.
  for (DB, s) in [(Hecke.quadratic_lattice_database(), "Quadratic"),
                  (Hecke.hermitian_lattice_database(), "Hermitian")]
    @test sprint(show, DB) ==
          "$s lattices of rank >= 3 with class number 1 or 2"
    @test sprint(show, DB; context = :supercompact => true) ==
          "$s lattices database"
    t = sprint(show, MIME"text/plain"(), DB)
    @test startswith(t, "$s lattices of rank >= 3")
    @test occursin("Author: Markus Kirschmer\n", t)
    @test occursin("Version: 0.0.1\n", t)
    @test endswith(t, "Number of lattices: $(length(DB))")
    @test class_number(DB, 2) in (1, 2)
    @test rank(lattice(DB, 2)) >= 3
  end
end

@testset "Quadratic and hermitian lattice databases from a file" begin
  # Lines with fractions, big integers, a class number with two digits and
  # an empty list of generators; the metadata is read from the header.
  mktempdir() do dir
    path = joinpath(dir, "data")
    write(path, join([
      "# Description: test lattices", "# Author: someone",
      "# Source: nowhere", "# Version: 0.0.1", "# a comment without colon",
      "[-1,1],[[1],[3//2],[123456789012345678901234567890]]," *
      "[[1],[0],[0],[0],[1],[0],[0],[0],[1//123456789012345678901]],12",
      "[-2,0,1],[[1,0],[0,1],[2,0]]," *
      "[[1,0],[0,0],[0,0],[0,0],[1,0],[0,0],[0,0],[0,0],[0,1]],1",
      "[-1,1],[[1],[1],[1]],[],1", ""], "\n"))
    DB = Hecke.quadratic_lattice_database(path)
    @test sprint(show, DB) == "test lattices"
    @test sprint(show, MIME"text/plain"(), DB) ==
          "test lattices\nAuthor: someone\nSource: nowhere\nVersion: 0.0.1\n" *
          "Number of lattices: 3"
    @test length(DB) == 3
    @test class_number(DB, 1) == 12
    L = lattice(DB, 1)
    @test gram_matrix(ambient_space(L)) ==
          diagonal_matrix(base_field(L), base_field(L).(
            [1, 3//2, 123456789012345678901234567890]))
    b = big(123456789012345678901)
    @test norm(volume(L)) == 3//2 * 123456789012345678901234567890 // b^2
    L = lattice(DB, 2)
    K = base_field(L)
    @test degree(K) == 2 && rank(L) == 3
    @test gram_matrix(ambient_space(L)) ==
          diagonal_matrix(K, [one(K), gen(K), K(2)])
    L = lattice(DB, 3)
    @test rank(L) == 0 && degree(L) == 3
  end
  mktempdir() do dir
    path = joinpath(dir, "data")
    write(path, "# Version: 0.0.1\n" *
          "[-1,1],[[2],[0],[1]],[[1],[1//3],[1]],[[1,0],[0,0],[0,0]," *
          "[0,0],[1,0],[1,0],[0,0],[0,1],[0,0]],1\n")
    DB = Hecke.hermitian_lattice_database(path)
    @test sprint(show, DB) == "Hermitian lattices database"
    @test sprint(show, MIME"text/plain"(), DB) ==
          "Hermitian lattices database\nVersion: 0.0.1\nNumber of lattices: 1"
    @test length(DB) == 1 && class_number(DB, 1) == 1
    L = lattice(DB, 1)
    E = base_field(L)
    @test degree(E) == 2 && rank(L) == 3
    @test gram_matrix(ambient_space(L)) == diagonal_matrix(E, E.([1, 1//3, 1]))
    # the generators are e_1, e_2 + e_3 and b * e_2 with b^2 = -2
    @test gram_matrix_of_rational_span(L) == E[1 0 0; 0 1//3 1//3; 0 1//3 4//3]
  end
end
