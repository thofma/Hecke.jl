mutable struct AbsAlgAssMor{R, S, T} <: Map{R, S, HeckeMap, AbsAlgAssMor}
  header::MapHeader{R, S}

  mat::T
  imat::T
  c_t::T
  d_t::T
  c_t_threaded::Vector{T}
  d_t_threaded::Vector{T}

  function AbsAlgAssMor{R, S, T}(A::R, B::S) where {R, S, T}
    z = new{R, S, T}()
    z.header = MapHeader(A, B)
    return z
  end

  function AbsAlgAssMor{R, S, T}(A::R, B::S, M::T) where {R, S, T}
    z = new{R, S, T}()
    z.c_t = similar(M, 1, dim(A))
    z.d_t = similar(M, 1, dim(B))
    nt = _maxthreadid()
    z.c_t_threaded = [similar(M, 1, dim(A)) for i in 1:nt]
    z.d_t_threaded = [similar(M, 1, dim(B)) for i in 1:nt]
    z.mat = M

    function image(a)
      if nt == 1
        zt = z.c_t
      else
        zt = z.c_t_threaded[Threads.threadid()]
      end
      for i in 1:dim(A)
        zt[1, i] = coeff(a, i)
      end
      s = Vector{elem_type(base_ring(B))}(undef, dim(B))
      #mul!(z.d_t, z.c_t, M) # there is no mul! for Generic.Mat
      zdt = zt*M
      for i in 1:dim(B)
        s[i] = zdt[1, i]
      end
      return B(s)
    end

    z.header = MapHeader(A, B, image)
    return z
  end

  function AbsAlgAssMor{R, S, T}(A::R, B::S, M::T, N::T) where {R, S, T}
    z = new{R, S, T}()
    z.c_t = similar(M, 1, dim(A))
    z.d_t = similar(M, 1, dim(B))
    nt = _maxthreadid()
    z.c_t_threaded = [similar(M, 1, dim(A)) for i in 1:nt]
    z.d_t_threaded = [similar(M, 1, dim(B)) for i in 1:nt]
    z.mat = M
    z.imat = N

    function image(a)
      if nt == 1
        zct = z.c_t
        zdt = z.d_t
      else
        tid = Threads.threadid()
        zct = z.c_t_threaded[tid]
        zdt = z.d_t_threaded[tid]
      end

      ca = coefficients(a, copy = false)
      __set!(zct, ca)
      #for i in 1:dim(A)
      #  z.c_t[1, i] = ca[i]
      #end
      s = Vector{elem_type(base_ring(B))}(undef, dim(B))
      if T === QQMatrix
        mul!(zdt, zct, M) # there is no mul! for Generic.Mat
      else
        zdt = zct * M
      end
      for i in 1:dim(B)
        s[i] = zdt[1, i]
      end

      return B(s, copy = false)
    end

    function preimage(a)
      if nt == 1
        zct = z.c_t
        zdt = z.d_t
      else
        tid = Threads.threadid()
        zct = z.c_t_threaded[tid]
        zdt = z.d_t_threaded[tid]
      end

      for i in 1:dim(B)
        zdt[1, i] = coeff(a, i)
      end
      s = Vector{elem_type(base_ring(A))}(undef, dim(A))
      zct = zdt * N
      for i in 1:dim(A)
        s[i] = zct[1, i]
      end
      return A(s, copy = false)
    end

    z.header = MapHeader(A, B, image, preimage)
    return z
  end
end

function __set!(c_t, ca)
  for i in 1:length(ca)
    c_t[1, i] = ca[i]
  end
end

function __set!(c_t::QQMatrix, ca)
  GC.@preserve c_t begin
    for i in 1:length(ca)
      t = mat_entry_ptr(c_t, 1, i)
      set!(t, ca[i])
    end
  end
end

#inv(a::AbsAlgAssMor) = pseudo_inv(a)

#mutable struct AlgAssMor{R, S, T} <: Map{StructureConstantAlgebra{R}, StructureConstantAlgebra{S}, HeckeMap, AlgAssMor}
#  header::MapHeader{StructureConstantAlgebra{R}, StructureConstantAlgebra{S}}
#
#  mat::T
#  imat::T
#  c_t::T
#  d_t::T
#
#  function AlgAssMor(A::StructureConstantAlgebra{R}, B::StructureConstantAlgebra{S}, M::T) where {R, S, T}
#    z = new{R, S, T}()
#    z.c_t = similar(M, 1, dim(A))
#    z.d_t = similar(M, 1, dim(B))
#    z.mat = M
#
#    function image(a::AssociativeAlgebraElem)
#      for i in 1:dim(A)
#        z.c_t[1, i] = a.coeffs[i]
#      end
#      s = Vector{S}(undef, dim(B))
#      #mul!(z.d_t, z.c_t, M) # there is no mul! for Generic.Mat
#      z.d_t = z.c_t*M
#      for i in 1:dim(B)
#        s[i] = z.d_t[1, i]
#      end
#
#      return AssociativeAlgebraElem{S}(B, s)
#    end
#
#    z.header = MapHeader(A, B, image)
#    return z
#  end
#
#  function AlgAssMor(A::StructureConstantAlgebra{R}, B::StructureConstantAlgebra{S}, M::T, N::T) where {R, S, T}
#    z = new{R, S, T}()
#    z.c_t = similar(M, 1, dim(A))
#    z.d_t = similar(M, 1, dim(B))
#
#    z.mat = M
#    z.imat = N
#
#    function image(a::AssociativeAlgebraElem)
#      for i in 1:dim(A)
#        z.c_t[1, i] = a.coeffs[i]
#      end
#      s = Vector{S}(undef, dim(B))
#      #mul!(z.d_t, z.c_t, M) # there is no mul! for Generic.Mat
#      z.d_t = z.c_t * M
#      for i in 1:dim(B)
#        s[i] = z.d_t[1, i]
#      end
#
#      return AssociativeAlgebraElem{S}(B, s)
#    end
#
#    function preimage(a::AssociativeAlgebraElem)
#      for i in 1:dim(B)
#        z.d_t[1, i] = a.coeffs[i]
#      end
#      s = Vector{R}(undef, dim(A))
#      z.c_t = z.d_t * N
#      for i in 1:dim(A)
#        s[i] = z.c_t[1, i]
#      end
#      return AssociativeAlgebraElem{R}(A, s)
#    end
#
#    z.header = MapHeader(A, B, image, preimage)
#    return z
#  end
#end

function compose_and_squash(f::AbsAlgAssMor{R, U, T}, g::AbsAlgAssMor{S, R, T}) where {R, T, S, U}
  @assert codomain(g) === domain(f)
  @req isdefined(f, :mat) && isdefined(g, :mat) "Both maps must have matrices"
  if isdefined(f, :imat) && isdefined(g, :imat)
    return hom(domain(g), codomain(f), g.mat * f.mat, f.imat * g.imat)
  else
    return hom(domain(g), codomain(f), g.mat * f.mat)
  end
end

function hom(A::R, B::S, imgs::Vector; check = true) where {R <: AbstractAssociativeAlgebra, S <: AbstractAssociativeAlgebra}
  @assert length(imgs) == dim(A)
  bmat = basis_matrix(imgs)
  return hom(A, B, bmat; check = check)
end

function hom(A::R, B::S, M::T; check = true) where {R <: AbstractAssociativeAlgebra, S <: AbstractAssociativeAlgebra, T <: MatElem}
  h = AbsAlgAssMor{R, S, T}(A, B, M)
  if check
    for a in basis(A), b in basis(A)
      if h(a * b) != h(a) * h(b)
        error("Data does not define an algebra homomorphism")
      end
    end
  end
  return h
end

function hom(A::R, B::S, M::T, N::T; check = true) where {R <: AbstractAssociativeAlgebra, S <: AbstractAssociativeAlgebra, T <: MatElem}
  # TODO: add check
  return AbsAlgAssMor{R, S, T}(A, B, M, N)
end

function id_hom(A::AbstractAssociativeAlgebra)
  n = dim(A)
  K = base_ring(A)
  return hom(A, A, identity_matrix(K, n), identity_matrix(K, n))
end

@doc raw"""
    _preimage(f::AbsAlgAssMor, M::EmbeddedModule)

Return the preimage of `M` under a matrix-backed, injective, unital algebra
morphism `f`. Both algebras must be over the same field as `overring(M)`,
and `overstructure(M)` must be `codomain(f)`. The module may have smaller
rank than its ambient algebra. Preserve its coefficient ring and overring,
and use `domain(f)` as the source ambient object.
Support PID and maximal Dedekind coefficient rings.
"""
function _preimage(f::AbsAlgAssMor, M::EmbeddedModule)
  A, B = domain(f), codomain(f)
  @req A isa AbstractAssociativeAlgebra &&
       B isa AbstractAssociativeAlgebra "The map must be between algebras"
  @req overstructure(M) === B "The module has a different ambient algebra"
  @req base_ring(A) === base_ring(B) &&
       base_ring(B) === overring(M) "The scalar fields must agree"
  @req isdefined(f, :mat) "The algebra morphism has no coordinate matrix"
  @req nrows(f.mat) == dim(A) &&
       ncols(f.mat) == dim(B) "The matrix has the wrong dimensions"
  @req base_ring(f.mat) === overring(M) "The matrix must be over the scalar field"
  @req has_one(A) && has_one(B) "Both algebras must have an identity"
  @req f(one(A)) == one(B) "The algebra morphism must preserve the identity"
  # Reuse the stored row-coordinate matrix. The module preimage performs
  # the injectivity check and handles PID or Dedekind coefficient data.
  return preimage(f.mat, M; overstructure = A)
end

#function hom(A::StructureConstantAlgebra{R}, B::StructureConstantAlgebra{S}, M::T) where {R <: StructureConstantAlgebra, S <: StructureConstantAlgebra, T}
#  return AlgAssMor{R, S, T}(A, B, M)
#end
#
#function hom(A::StructureConstantAlgebra{R}, B::StructureConstantAlgebra{S}, M::T, N::T) where {R <: StructureConstantAlgebra, S <: StructureConstantAlgebra, T}
#  return AlgAssMor{R, S, T}(A, B, M, N)
#end

function has_preimage_with_preimage(m::AbsAlgAssMor, a::AbstractAssociativeAlgebraElem)
  A = domain(m)
  if isdefined(m.header, :preimage)
    b = m.header.preimage(a)::elem_type(A)
    @assert parent(b) === A
    return true, b
  end

  isdefined(m, :mat) || error("No preimage function known")
  B = codomain(m)
  @req parent(a) === B "The element does not belong to the codomain"
  if isdefined(m, :imat)
    return true, A(coefficients(a; copy = false)*m.imat)
  end

  t = matrix(base_ring(B), 1, dim(B), coefficients(a))
  ok, p = can_solve_with_solution(m.mat, t; side = :left)
  ok || return false, zero(A)
  return true, A([p[1, i] for i in 1:nrows(m.mat)])
end

function preimage(m::AbsAlgAssMor, a::AbstractAssociativeAlgebraElem)
  ok, b = has_preimage_with_preimage(m, a)
  @req ok "Element has no preimage"
  return b
end

# inverse

function inv(m::AbsAlgAssMor)
  @req isdefined(m, :mat) "Map must have a matrix"
  if isdefined(m, :imat)
    return hom(codomain(m), domain(m), m.imat, m.mat)
  end

  imat = inv(m.mat)
  m.imat = imat

  return hom(codomain(m), domain(m), imat, m.mat)
end

################################################################################
#
#  Morphisms between algebras and number fields
#
################################################################################

# S is the type of the algebra, T the element type of the algebra
mutable struct AbsAlgAssToNfAbsMor{S, T, U, V} <: Map{S, U, HeckeMap, AbsAlgAssToNfAbsMor}
  header::MapHeader{S, U}
  mat::V
  imat::V
  t::V # dummy vector used in image and preimage
  tt::V # another dummy vector

  function AbsAlgAssToNfAbsMor{S, T, U, V}(A::S, K::U, M::V, N::V) where {S, T, U, V}

    z = new{S, T, U, V}()
    z.mat = M
    z.imat = N
    z.t = zero_matrix(base_ring(A), 1, dim(A))
    z.tt = zero_matrix(base_ring(A), 1, nrows(N))
    # Keep the functional interface for callers requesting map functions.
    z.header = MapHeader{S, U}(A, K, x -> image(z, x), y -> preimage(z, y))
    return z
  end
end

function AbsAlgAssToNfAbsMor(A::S, K::U, M::V, N::V) where {S, U, V}
  return AbsAlgAssToNfAbsMor{S, elem_type(A), U, V}(A, K, M, N)
end

function _abs_alg_ass_to_nf_abs_mor_type(A::AbstractAssociativeAlgebra{T}) where {T}
  return AbsAlgAssToNfAbsMor{typeof(A), elem_type(A), _ext_type(T), dense_matrix_type(T)}
end

function image(f::AbsAlgAssToNfAbsMor, x)
  A, K = domain(f), codomain(f)
  @req parent(x) === A "The element belongs to a different algebra"
  elem_to_mat_row!(f.t, 1, x)
  c = f.t*f.mat
  # A base-field component has one coordinate over the source scalar field,
  # independently of the degree of K over its own base field.
  K === base_ring(A) && return K(c[1, 1])
  return K(parent(defining_polynomial(K))([c[1, i] for i in 1:ncols(c)]))
end

function preimage(f::AbsAlgAssToNfAbsMor, y)
  A, K = domain(f), codomain(f)
  @req parent(y) === K "The element belongs to a different field"
  k = base_ring(A)
  c = elem_type(k)[a for a in (K === k ? (y,) : coordinates(y))]
  for i in eachindex(c)
    f.tt[1, i] = c[i]
  end
  x = f.tt*f.imat
  return A([x[1, i] for i in 1:ncols(x)])
end

################################################################################
#
#  Morphisms between algebras and finite fields
#
################################################################################

# Morphism between an algebra A and a finite field Fq.
# base_ring(A) can be a fpField, a EuclideanRingResidueField{ZZRingElem} or a Fq(Nmod)FiniteField, Fq can be a
# Fq(Nmod)FiniteField.
# MatType is the type of matrices over base_ring(A), PolyRingType the type of a
# polynomial ring over base_ring(A)
mutable struct AbsAlgAssToFqMor{S, T, MatType, PolyRingType} <: Map{S, T, HeckeMap, AbsAlgAssToFqMor}
  header::MapHeader{S, T}
  mat::MatType
  imat::MatType
  t::MatType # dummy vector used in image and preimage
  tt::MatType # another dummy vector
  R::PolyRingType
  RtoFq::FqPolyRingToFqMor # only used if S == AbstractAssociativeAlgebra{FqPolyRepFieldElem} or S == AbstractAssociativeAlgebra{fqPolyRepFieldElem}

  # First case: base_ring(A) == F_p
  function AbsAlgAssToFqMor{S, T, MatType, PolyRingType}(A::S, Fq::T, M::MatType, N::MatType, R::PolyRingType) where {
           S, T, MatType, PolyRingType
           #S <: AbstractAssociativeAlgebra{S1} where { S1 <: Union{ fpFieldElem, EuclideanRingResidueFieldElem{ZZRingElem} } },
           #T <: Union{ fqPolyRepField, FqPolyRepField },
           #MatType <: Union{ fpMatrix, Generic.MatSpaceElem{EuclideanRingResidueFieldElem{ZZRingElem}} },
           #PolyRingType <: Union{ fpPolyRing, FpPolyRing }
    }

    z = new{S, T, MatType, PolyRingType}()
    z.mat = M
    z.imat = N
    z.t = zero_matrix(base_ring(A), 1, dim(A))
    z.tt = zero_matrix(base_ring(A), 1, dim(A))
    z.R = R

    function _image(x::AbstractAssociativeAlgebraElem)
      @assert typeof(x) == elem_type(A)
      for i = 1:dim(A)
        z.t[1, i] = coeff(x, i)
      end
      s = z.t*M
      sR = z.R([ s[1, i] for i = 1:dim(A) ])
      return Fq(sR)
    end

    function _preimage(x::Union{ fqPolyRepFieldElem, FqPolyRepFieldElem })
      @assert typeof(x) == elem_type(T)
      for i = 1:dim(A)
        z.tt[1, i] = base_ring(A)(coeff(x, i - 1))
      end
      s = z.tt*N
      return A([ s[1, i] for i = 1:dim(A) ])
    end

    z.header = MapHeader{S, T}(A, Fq, _image, _preimage)
    return z
  end

  # Second case: base_ring(A) == F_p^n
  function AbsAlgAssToFqMor{S, T, MatType, PolyRingType}(A::S, Fq::T, M::MatType, N::MatType, R::PolyRingType, RtoFq::FqPolyRingToFqMor) where {
                                                                                                                                               S, T, MatType, PolyRingType
           #S <: AbstractAssociativeAlgebra{S1} where { S1 <: Union{ FqPolyRepFieldElem, fqPolyRepFieldElem } },
           #T <: Union{ fqPolyRepField, FqPolyRepField },
           #MatType <: Union{ fqPolyRepMatrix, FqPolyRepMatrix },
           #PolyRingType <: Union{ fqPolyRepPolyRing, FqPolyRepPolyRing }
    }

    z = new{S, T, MatType, PolyRingType}()
    z.mat = M
    z.imat = N
    z.t = zero_matrix(base_ring(A), 1, dim(A))
    z.tt = zero_matrix(base_ring(A), 1, dim(A))
    z.R = R
    z.RtoFq = RtoFq

    function _image(x::AbstractAssociativeAlgebraElem)
      @assert typeof(x) == elem_type(A)
      for i = 1:dim(A)
        z.t[1, i] = coeff(x, i)
      end
      s = z.t*M
      sR = z.R([ s[1, i] for i = 1:dim(A) ])
      return Fq(z.RtoFq(sR))
    end

    function _preimage(x::Union{ fqPolyRepFieldElem, FqPolyRepFieldElem, FqFieldElem })
      @assert typeof(x) == elem_type(T)
      x = z.RtoFq\x
      for i = 1:dim(A)
        z.tt[1, i] = base_ring(A)(coeff(x, i - 1))
      end
      s = z.tt*N
      return A([ s[1, i] for i = 1:dim(A) ])
    end

    z.header = MapHeader{S, T}(A, Fq, _image, _preimage)
    return z
  end

end

function AbsAlgAssToFqMor(A::AbstractAssociativeAlgebra{fpFieldElem}, Fq::fqPolyRepField, M::fpMatrix, N::fpMatrix, R::fpPolyRing)
  return AbsAlgAssToFqMor{typeof(A), fqPolyRepField, fpMatrix, fpPolyRing}(A, Fq, M, N, R)
end

function AbsAlgAssToFqMor(A::AbstractAssociativeAlgebra{fqPolyRepFieldElem}, Fq::fqPolyRepField, M::fqPolyRepMatrix, N::fqPolyRepMatrix, R::fqPolyRepPolyRing, RtoFq::FqPolyRingToFqMor)
  return AbsAlgAssToFqMor{typeof(A), fqPolyRepField, fqPolyRepMatrix, fqPolyRepPolyRing}(A, Fq, M, N, R, RtoFq)
end

#function AbsAlgAssToFqMor(A::AbstractAssociativeAlgebra{EuclideanRingResidueFieldElem{ZZRingElem}}, Fq::FqPolyRepField, M::Generic.MatSpaceElem{EuclideanRingResidueFieldElem{ZZRingElem}}, N::Generic.MatSpaceElem{EuclideanRingResidueFieldElem{ZZRingElem}}, R::FpPolyRing)
function AbsAlgAssToFqMor(A, Fq::FqPolyRepField, M, N, R::FpPolyRing)
  return AbsAlgAssToFqMor{typeof(A), FqPolyRepField, typeof(M), FpPolyRing}(A, Fq, M, N, R)
end

function AbsAlgAssToFqMor(A::AbstractAssociativeAlgebra{FqPolyRepFieldElem}, Fq::FqPolyRepField, M::FqPolyRepMatrix, N::FqPolyRepMatrix, R::FqPolyRepPolyRing, RtoFq::FqPolyRingToFqMor)
  return AbsAlgAssToFqMor{typeof(A), FqPolyRepField, FqPolyRepMatrix, FqPolyRepPolyRing}(A, Fq, M, N, R, RtoFq)
end

function AbsAlgAssToFqMor(A::AbstractAssociativeAlgebra{FqFieldElem}, Fq::FqField, M::FqMatrix, N::FqMatrix, R::FqPolyRing, RtoFq)
  return AbsAlgAssToFqMor{typeof(A), FqField, FqMatrix, FqPolyRing}(A, Fq, M, N, R, RtoFq)
end

################################################################################
#
#  Maps to orders
#
################################################################################

function (f::AbsAlgAssMor)(O::AlgAssAbsOrd)
  domain(f) != algebra(O) && error("Order not an order of the domain")
  B = codomain(f)
  # dirty trick, because it does not work for orders
  J = ideal_from_lattice_gens(B, elem_type(B)[f(b) for b in O.basis_alg])
  C = order(B, basis(J), check = false, is_basis = true)
  return C
end

function (f::AbsAlgAssMor)(I::AlgAssAbsOrdIdl)
  domain(f) != algebra(I) && error("Order not an order of the domain")
  B = codomain(f)
  J = ideal_from_lattice_gens(B, elem_type(B)[f(b) for b in basis(I)])
  return J
end

################################################################################
#
#  Maps to arbitraray rings
#
################################################################################

@attributes mutable struct AbstractAssociativeAlgebraMap{D, C, S, T} <: Map{D, C, HeckeMap, AbstractAssociativeAlgebraMap}
  R::D
  S::C
  base_ring_map::S
  imgbasis::T
  inverse

  function AbstractAssociativeAlgebraMap(R::AbstractAssociativeAlgebra, S::NCRing, base_ring_map, imgbasis, inverse; check::Bool = true)
    if inverse === nothing
      f = new{typeof(R), typeof(S), typeof(base_ring_map), typeof(imgbasis)}(R, S, base_ring_map, imgbasis)
    else
      f = new{typeof(R), typeof(S), typeof(base_ring_map), typeof(imgbasis)}(R, S, base_ring_map, imgbasis, inverse)
    end
    return f
  end
end

function _hom(R::AbstractAssociativeAlgebra, S::NCRing, f, imgbasis, inverse, check)
  @req length(imgbasis) == dim(R) "Wrong number of images"
  f = AbstractAssociativeAlgebraMap(R, S, f, imgbasis, inverse)
  if check
    @req f(one(R)) == one(S) "Data does not define a morphism"
    B = basis(R)
    for x in B, y in B
      @req f(x * y) == f(x) * f(y) "Data does not define a morphism"
    end
  end
  return f
end

function hom(R::AbstractAssociativeAlgebra, S::NCRing, imgbasis::Vector; inverse = nothing, check::Bool = true)
  return _hom(R, S, identity, imgbasis, inverse, check)
end

function hom(R::AbstractAssociativeAlgebra, S::NCRing, f, imgbasis::Vector; inverse = nothing, check::Bool = true)
  return _hom(R, S, f, imgbasis, inverse, check)
end

domain(f::AbstractAssociativeAlgebraMap) = f.R

codomain(f::AbstractAssociativeAlgebraMap) = f.S

function image(f::AbstractAssociativeAlgebraMap, x)
  @req domain(f) === parent(x) "Parent of element must be domain"
  c = coefficients(x)
  return sum(f.base_ring_map(c[i]) * f.imgbasis[i] for i in 1:length(c); init = zero(codomain(f)))::elem_type(codomain(f))
end

function preimage(f::AbstractAssociativeAlgebraMap, y)
  @req codomain(f) === parent(y) "Parent of element must be codomain"
  if !isdefined(f, :inverse)
    throw(AbstractAlgebra.NotImplementedError(:preimage, (f, y)))
  end
  return f.inverse(y)::elem_type(domain(f))
end

@doc raw"""
    AlgAssHom(A, B, M; section_matrix = nothing, check = true)
    AlgAssHom(A, B, ctx, M; section_matrix = nothing, check = true)

Construct a unital map between finite-dimensional associative algebras
over fields. The scalar action is the identity on the common base field
or the embedding from `base_ring(A)` to `base_ring(B)` given by the
`FieldExtensionContext` `ctx`.

The rows of `M`, over `base_ring(B)`, give the images of the basis of `A`
in the basis of `B`. The optional section matrix gives `preimage` a linear
right inverse over `base_ring(A)`. For each basis element of `B`, it has
one row per element of `basis(ctx)`, in order, or a single row for the
identity scalar action. With `check = true`, verify the unit,
multiplication, and the right-inverse identity on the respective bases.
"""
struct AlgAssHom{D, C, E, M, S} <: Map{D, C, AbstractAlgebra.SetMap, AlgAssHom}
  domain::D
  codomain::C
  context::E
  matrix::M
  section_matrix::S

  function AlgAssHom(A::AbstractAssociativeAlgebra,
                     B::AbstractAssociativeAlgebra,
                     ctx::Union{Nothing, FieldExtensionContext}, M::MatElem;
                     section_matrix::Union{Nothing, MatElem} = nothing,
                     check::Bool = true)
    k, L = base_ring(A), base_ring(B)
    @req k isa Field && L isa Field "Both algebras must be over fields"
    @req has_one(A) && has_one(B) "Both algebras must have an identity"
    if ctx === nothing
      @req k === L "A field context is required for different base fields"
    else
      @req ctx.K === k "The context must start at the domain base field"
      @req ctx.L === L "The context must end at the codomain base field"
    end
    @req base_ring(M) === L "Wrong base field for the forward matrix"
    @req size(M) == (dim(A), dim(B)) "Wrong forward matrix dimensions"
    if section_matrix !== nothing
      d = ctx === nothing ? 1 : length(basis(ctx))
      @req base_ring(section_matrix) === k "Wrong base field for the section"
      @req size(section_matrix) == (dim(B)*d, dim(A)) "Wrong section dimensions"
    end

    f = new{typeof(A), typeof(B), typeof(ctx), typeof(M),
            typeof(section_matrix)}(A, B, ctx, M, section_matrix)
    if check
      @req f(one(A)) == one(B) "The map must preserve the identity"
      source_basis = basis(A)
      images = map(f, source_basis)
      for (i, x) in pairs(source_basis), (j, y) in pairs(source_basis)
        @req f(x*y) == images[i]*images[j] "Map must preserve multiplication"
      end
      if section_matrix !== nothing
        scalar_basis = ctx === nothing ? (one(L),) : basis(ctx)
        for b in basis(B), c in scalar_basis
          y = c*b
          @req f(preimage(f, y)) == y "The section must be a right inverse"
        end
      end
    end
    return f
  end
end

function AlgAssHom(A::AbstractAssociativeAlgebra, B::AbstractAssociativeAlgebra,
                   M::MatElem; section_matrix = nothing, check::Bool = true)
  return AlgAssHom(A, B, nothing, M; section_matrix, check)
end

domain(f::AlgAssHom) = f.domain

codomain(f::AlgAssHom) = f.codomain

function _alg_ass_hom_from_coordinates(A::AbstractAssociativeAlgebra, c::Vector)
  if _is_sparse(A)
    # Sparse group algebras assign basis indices lazily.
    basis(A)
    return A(sparse_row(base_ring(A), collect(enumerate(c)); sort = false))
  end
  return A(c; copy = false)
end

function image(f::AlgAssHom, x::AbstractAssociativeAlgebraElem)
  A, B = domain(f), codomain(f)
  @req parent(x) === A "The element must belong to the domain"
  L = base_ring(B)
  ctx = f.context
  embed = if ctx === nothing
    identity
  elseif ctx.f === identity
    # Native contexts use the canonical inclusion in the codomain field.
    L
  else
    ctx.f
  end
  c = elem_type(L)[embed(coeff(x, i)) for i in 1:dim(A)]
  return _alg_ass_hom_from_coordinates(B, c*f.matrix)
end

function preimage(f::AlgAssHom, y::AbstractAssociativeAlgebraElem)
  A, B = domain(f), codomain(f)
  @req parent(y) === B "The element must belong to the codomain"
  S = f.section_matrix
  if S === nothing
    throw(AbstractAlgebra.NotImplementedError(:preimage, (f, y)))
  end
  k = base_ring(A)
  ctx = f.context
  c = if ctx === nothing
    elem_type(k)[coeff(y, i) for i in 1:dim(B)]
  else
    elem_type(k)[a for i in 1:dim(B) for a in image(ctx, coeff(y, i))]
  end
  return _alg_ass_hom_from_coordinates(A, c*S)
end

(f::AlgAssHom)(x::AbstractAssociativeAlgebraElem) = image(f, x)
