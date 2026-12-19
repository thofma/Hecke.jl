@doc raw"""
    generator_at_p(p)

Smallest pos. integer $a$ s.th. $a$ is a primitive root mod $p^k$ for all $k$.   
"""
function generator_at_p(p)
  @req p != 2 "this function is for odd p only"
  pm1 = p-1
  lf = factor(pm1)
  q = [divexact(pm1, l) for (l,v) = lf]
  pp = p*p
  local cand
  first = true
  for i = 2:pm1
    !isone(gcd(i, p)) && continue
    any(x->isone(powermod(i, x, p)), q) && continue
    if !isone(powermod(i, pm1, pp))
      return i
    elseif first
      cand = i+p
      first = false
    end
  end
  return cand
end

"""
Data describing the group of Dirichlet Characters mod N.
"""
struct DirCharGrp 
  def_mod::ZZRingElem
  mZn::Map #(Z/nZ)^* -> Z for n = def_mod
  Cn::FinGenAbGroup  #Z/cZ for c = exponent Zn
  con::Map #hom(Z/nZ^* in Conray, Z/nZ^* as above)

  function DirCharGrp(N::ZZRingElem)
    U, mU = unit_group(quo(ZZ, N)[1])
    e = exponent(U)
    Cn = abelian_group([e])

    k2, n = remove(N, 2)
    lf = [(p,k) for (p,k) = factor(n)]
    con = [generator_at_p(p) for (p, _) = lf]
    ord = [(p-1)*p^(k-1) for (p, k) = lf]

    con = [crt(con[i], lf[i][1]^lf[i][2], ZZ(1), divexact(N, lf[i][1]^lf[1][2])) for i=1:length(con)]

    if k2 > 1
      push!(con, ZZ(-1))
      push!(ord, ZZ(2))
    end
    if k2 > 2
      push!(con, crt(ZZ(5), ZZ(2)^k2, ZZ(1), n))
      push!(ord, ZZ(2)^(k2-2))
    end
    C = abelian_group(ord)
    h_C_U = hom(C, U, [preimage(mU, codomain(mU)(x)) for x = con])
    @assert is_bijective(h_C_U)

    D = new(N, mU, Cn, h_C_U)
    return D
  end
end


struct DirChar <: Map{FinGenAbGroup, FinGenAbGroup, Hecke.HeckeMap, FinGenAbGroup}
  header::Hecke.MapHeader{FinGenAbGroup, FinGenAbGroup}
  parent::DirCharGrp
  ind::ZZRingElem
  c::FinGenAbGroupElem #in U
  d::FinGenAbGroupElem #in Conray

  function DirChar(p::DirCharGrp, ind::Integer)
    return DirChar(p, ZZ(ind))
  end
  function DirChar(p::DirCharGrp, ind::ZZRingElem)
    @req isone(gcd(p.def_mod, ind)) "index $ind needs to be coprime to the modulus $(p.def_mod)" 
    c = preimage(p.mZn, codomain(p.mZn)(ind))
    return DirChar(p, ind, c)
  end
  function DirChar(p::DirCharGrp, c::FinGenAbGroupElem)
    return DirChar(p, ZZ(-1), c)
  end
  function DirChar(p::DirCharGrp, ind::ZZRingElem, c::FinGenAbGroupElem)
    d = preimage(p.con, c)
    chi = new(Hecke.MapHeader(domain(p.mZn), p.Cn), p, ind, c, d)
    function image(x::Integer)
      return image(ZZ(x))
    end
    function image(x::ZZRingElem)
      return image(preimage(p.mZn, codomain(p.mZn)(x)))
    end
    function image(x::FinGenAbGroupElem)
      dd = preimage(p.con, x)
      return sum(d[i]*dd[i]*divexact(order(p.Cn), order(domain(p.con)[i])) for i=1:ngens(parent(dd)))*p.Cn[1]
    end
    function image(C::Field, x::Integer)
      if !isone(gcd(x, p.def_mod))
        return zero(C)
      end
      c = image(x)
      return root_of_unity(C, Int(order(p.Cn)))^c[1]
    end

    chi.header.image = image
    return chi
  end
end

Hecke.parent(d::DirChar) = d.parent

function Hecke.defining_modulus(d::DirChar)
  return defining_modulus(parent(d))
end

Hecke.defining_modulus(D::DirCharGrp) = D.def_mod

function Base.show(io::IO, D::DirChar)
  print(io, "Dirichlet character $(Hecke.defining_modulus(D)).$(D.ind)")
end
function Base.show(io::IO, D::DirCharGrp)
  print(io, "Dirichlet character group modulus $(Hecke.defining_modulus(D))")
end

function character_group(n::Integer)
  return character_group(ZZ(n))
end

function character_group(N::ZZRingElem)
  D = DirCharGrp(N)
  return domain(D.mZn), D
end

function (D::DirCharGrp)(x::IntegerUnion)
  error("ambiguos: use either label=$x or raw=$x")
end

function (D::DirCharGrp)(x::FinGenAbGroupElem)
  return DirChar(D, x)
end

function (D::DirCharGrp)(; label::Union{Nothing, IntegerUnion}=nothing, raw::Union{Nothing, IntegerUnion}=nothing)
  @req xor(isa(label, Nothing), isa(raw, Nothing)) "exactly one of raw or label needs to be set"
  if isa(label, Nothing)
    @req iscoprime(raw, D.def_mod) "argument 'raw = $raw' needs to be coprime to the modulus $(D.def_mod)"
    return DirChar(D, preimage(D.mZn, codomain(D.mZn)(ZZ(raw))))
  end
  @req iscoprime(label, D.def_mod) "argument 'label = $label' needs to be coprime to the modulus $(D.def_mod)"
  return DirChar(D, ZZ(label))
end

function (D::DirChar)(C::Field, x)
  return D.header.image(C, x)
end

function Hecke.kernel(d::DirChar)
  D = parent(d)
  U = domain(D.mZn)
  h = hom(U, D.Cn, map(d, gens(U)))
  return kernel(h)
end

