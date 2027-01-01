# Integer certificates for one unweighted slope after absorbing either one
# categorical fixed effect or two. Only candidate generation uses Float64.
using SHA: sha256
export FEPanel, savepanel, loadpanel, writecertificate
public prepare, suggest, certify, certify_at

"""
    FEPanel(firm, period, x, y; xscale=1, yscale=1, effects=:twoway)

Copy four aligned integer vectors for an unweighted, single-slope audit.
The physical variables are `x / xscale` and `y / yscale`. Use positive scales
and choose `:firm` or `:twoway` for firm or firm and period effects.
"""
struct FEPanel
    firm::Vector{Int64}
    period::Vector{Int64}
    x::Vector{Int64}
    y::Vector{Int64}
    xscale::Int64
    yscale::Int64
    effects::Symbol
    function FEPanel(firm,period,x,y; xscale::Integer=1, yscale::Integer=1, effects=:twoway)
        effects in (:twoway,:firm) || throw(ArgumentError("effects must be :firm or :twoway"))
        length(firm)==length(period)==length(x)==length(y)>0 || throw(DimensionMismatch("empty or misaligned panel"))
        xscale>0 && yscale>0 || throw(ArgumentError("positive scales required"))
        for v in (firm,period,x,y)
            v isa AbstractVector{<:Integer} || throw(ArgumentError("input must use integer ticks and integer group codes"))
        end
        new(collect(Int64,firm), collect(Int64,period),collect(Int64,x),collect(Int64,y),xscale,yscale,effects)
    end
end

# No implicit overwrite. On success rename the same-directory temporary file.
function _publish(writer,path)
    dest=abspath(path)
    (ispath(dest)||islink(dest)) && throw(ArgumentError("destination already exists: "*dest))
    tmp,io=mktemp(dirname(dest))
    try
        writer(io)
        close(io)
        mv(tmp,dest;force=false)
    finally
        isopen(io) && close(io)
        isfile(tmp) && rm(tmp)
    end
end
"""
    savepanel(path, panel)

Write a new CSV with the four integer columns in their original order.
Store the two scales and the fixed-effect specification separately.
"""
function savepanel(path,p::FEPanel)
    _publish(path) do io
        println(io,"firm,period,x,y")
        for i in eachindex(p.x)
            println(io,p.firm[i],',',p.period[i],',',p.x[i],',',p.y[i])
        end
    end
end

"""
    loadpanel(path; xscale=1, yscale=1, effects=:twoway)

Read a CSV produced by [`savepanel`](@ref) and construct an [`FEPanel`](@ref).
Supply the same units and effects used to create the panel.
"""
function loadpanel(path;kwargs...)
    a=Int64[]; b=Int64[]; x=Int64[]; y=Int64[]
    open(path,"r") do io
        readline(io)=="firm,period,x,y" || throw(ArgumentError("expected firm,period,x,y"))
        for row in eachline(io)
            v=split(row,',')
            length(v)==4 && all(s->occursin(r"^-?(0|[1-9][0-9]*)$",s),v) ||
                throw(ArgumentError("four canonical integers required"))
            push!(a,parse(Int64,v[1])); push!(b,parse(Int64,v[2]))
            push!(x,parse(Int64,v[3])); push!(y,parse(Int64,v[4]))
        end
    end
    FEPanel(a,b,x,y;kwargs...)
end

struct Sketch{G}
    panel::FEPanel
    graph::G
    blocks::Vector{Int}
    ax::Vector{Float64}
    ay::Vector{Float64}
    iterations::Int
    fingerprint::UInt
end
_fingerprint(p::FEPanel)=foldl((h,v)->foldl((x,y)->hash(y,x),v;init=hash(length(v),h)),
    (p.firm,p.period,p.x,p.y);init=hash((p.effects,p.xscale,p.yscale)))
function _same(s::Sketch)
    _fingerprint(s.panel)==s.fingerprint || throw(ArgumentError("sample changed after prepare"))
end

# Alternating projections supply a seed only. If they stall, the exact test
# can still succeed or return inconclusive. Tolerance never proves anything.
"""
    VerifiedEconometrics.prepare(panel; maxiter=180, tol=1e-13)

Prepare fixed-effect projections for repeated decimal checks. Treat the
returned workspace as opaque and do not change the panel after this call.
The floating-point projection only supplies a starting point.
"""
function prepare(p::FEPanel;maxiter::Int=180,tol=1e-13)
    maxiter>=0 && tol>=0 || throw(ArgumentError("solver settings"))
    n=length(p.x)
    g=CycleWitness.build(p.firm,p.effects==:firm ? zeros(Int64,n) : p.period,p.x)
    blocks=g.identified ? CycleWitness.edge_blocks(g) : zeros(Int,n)
    m=length(g.order)
    ax=zeros(m); ay=zeros(m)
    g.identified || return Sketch(p,g,blocks,ax,ay,0,_fingerprint(p))
    degree=zeros(Int,m)
    for i in 1:n
        degree[g.left[i]]+=1
        degree[g.right[i]]+=1
    end
    cx=zeros(m); cy=zeros(m)
    completed=0
    for rep in 1:maxiter
        change=0.0
        for (side,other) in ((g.left,g.right),(g.right,g.left))
            fill!(cx,0.0); fill!(cy,0.0)
            @inbounds for i in 1:n
                a=side[i]; b=other[i]
                cx[a]+=p.x[i]-ax[b]
                cy[a]+=p.y[i]-ay[b]
            end
            range=side===g.left ? (1:length(g.firm_potential)) : (length(g.firm_potential)+1:m)
            @inbounds for j in range
                xx=cx[j]/degree[j]; yy=cy[j]/degree[j]
                change=max(change,abs(xx-ax[j]),abs(yy-ay[j]))
                ax[j]=xx; ay[j]=yy
            end
        end
        completed=rep
        if change<=tol;break;end
    end
    Sketch(p,g,blocks,ax,ay,completed,_fingerprint(p))
end

# A suggested table cell can come from any estimator. The auditor may freely
# replace it. This convenience method does not certify the proposed digit.
"""
    VerifiedEconometrics.suggest(workspace, digits)

Propose an integer claim in units of `10^(-digits)`. Accepts 0–12 decimal
places. Returns `nothing` if no numerical candidate is available. Check any
proposal independently with [`certify`](@ref).
"""
function suggest(s::Sketch,digits::Int)
    _same(s)
    0<=digits<=12 || throw(ArgumentError("0 to 12 decimal places"))
    s.graph.identified || return nothing
    p=s.panel;g=s.graph
    xx=0.0;xy=0.0
    for i in eachindex(p.x)
        h=p.x[i]-s.ax[g.left[i]]-s.ax[g.right[i]]
        k=p.y[i]-s.ay[g.left[i]]-s.ay[g.right[i]]
        xx+=h*h; xy+=h*k
    end
    xx>0 || return nothing
    round(BigInt,(xy/xx)*(p.xscale/p.yscale)*(10.0^digits))
end

# Per-block integer moments; the last seven describe known cycle directions.
# Here a=H-w and b=K-z. Repair starts from separately rounded residuals.
struct Bounds
    hh::BigInt
    hk::BigInt
    aa::BigInt
    ab::BigInt
    bb::BigInt
    ww::BigInt
    wa::BigInt
    wb::BigInt
    wz::BigInt
    zz::BigInt
    za::BigInt
    zb::BigInt
end
Bounds()=Bounds(ntuple(i->big(0),12)...)
Base.:+(a::Bounds,b::Bounds)=Bounds(a.hh+b.hh,a.hk+b.hk,a.aa+b.aa,a.ab+b.ab,a.bb+b.bb,a.ww+b.ww,a.wa+b.wa,a.wb+b.wb,a.wz+b.wz,a.zz+b.zz,a.za+b.za,a.zb+b.zb)
struct Evidence{T<:Integer}
    scale::Int64
    ax::Vector{T}
    ay::Vector{T}
    w::Vector{T}
    z::Vector{T}
    stats::Vector{Bounds}
end
_add128(a::Int128,b::Int128)=Base.Checked.checked_add(a,b)
_sub128(a::Int128,b::Int128)=Base.Checked.checked_sub(a,b)
_mul128(a::Int128,b::Int128)=Base.Checked.checked_mul(a,b)
_add128(a::BigInt,b::BigInt)=a+b
_sub128(a::BigInt,b::BigInt)=a-b
_mul128(a::BigInt,b::BigInt)=a*b
function _moments(s::Sketch,S,ax,ay,w,z,::Type{T}) where T
    p=s.panel;g=s.graph
    sums=zeros(T,12,maximum(s.blocks))
    total=T(S)
    for i in eachindex(p.x)
        k=s.blocks[i]
        k==0 && continue
        l=g.left[i];r=g.right[i]
        h=_sub128(_sub128(_mul128(total,T(p.x[i])),T(ax[l])),T(ax[r]))
        t=_sub128(_sub128(_mul128(total,T(p.y[i])),T(ay[l])),T(ay[r]))
        a=_sub128(h,T(w[i])); b=_sub128(t,T(z[i]))
        sums[1,k]=_add128(sums[1,k],_mul128(h,h))
        sums[2,k]=_add128(sums[2,k],_mul128(h,t))
        sums[3,k]=_add128(sums[3,k],_mul128(a,a))
        sums[4,k]=_add128(sums[4,k],_mul128(a,b))
        sums[5,k]=_add128(sums[5,k],_mul128(b,b))
        sums[6,k]=_add128(sums[6,k],_mul128(T(w[i]),T(w[i])))
        sums[7,k]=_add128(sums[7,k],_mul128(T(w[i]),a))
        sums[8,k]=_add128(sums[8,k],_mul128(T(w[i]),b))
        sums[9,k]=_add128(sums[9,k],_mul128(T(w[i]),T(z[i])))
        sums[10,k]=_add128(sums[10,k],_mul128(T(z[i]),T(z[i])))
        sums[11,k]=_add128(sums[11,k],_mul128(T(z[i]),a))
        sums[12,k]=_add128(sums[12,k],_mul128(T(z[i]),b))
    end
    [Bounds(ntuple(j->BigInt(sums[j,k]),12)...) for k in axes(sums,2)]
end
function _evidence(s::Sketch,scale::Integer)
    S=Int64(scale)
    S>0 || throw(ArgumentError("scale must be positive"))
    p=s.panel;g=s.graph
    g.identified || throw(ArgumentError("not estimable"))
    function seed(v,a,::Type{T}) where T
        # seed values may lose precision. Checked moments use the original ticks.
        vals=Vector{T}(undef,length(v))
        for i in eachindex(v)
            vals[i]=round(T,(v[i]-a[g.left[i]]-a[g.right[i]])*S)
        end
        if all(t->typemin(Int64)<=t<=typemax(Int64),vals)
            return CycleWitness.project(g,Int64.(vals))
        end
        CycleWitness.project(g,vals)
    end
    buildseed(T)=(round.(T,s.ax .* S),round.(T,s.ay .* S),seed(p.x,s.ax,T),seed(p.y,s.ay,T))
    ax,ay,w,z=try
        buildseed(Int128)
    catch e
        (e isa OverflowError || e isa InexactError) || rethrow()
        buildseed(BigInt)
    end
    if eltype(ax)==BigInt || eltype(w)==BigInt || eltype(z)==BigInt
        ax=big.(ax); ay=big.(ay); w=big.(w); z=big.(z)
    end
    stats=try
        _moments(s,S,ax,ay,w,z,Int128)
    catch e
        (e isa OverflowError || e isa InexactError) || rethrow()
        _moments(s,S,ax,ay,w,z,BigInt)
    end
    Evidence(S,ax,ay,w,z,stats)
end

# Let R be the orthogonal residualizer of the fixed effects. Its reflection
# 2R-I preserves length. Therefore 2 <RH,qK-pH> lies within M ± sqrt(B).
function _at(b::Bounds,p::BigInt,q::BigInt)
    M=q*(2*b.hk-b.ab)-p*(2*b.hh-b.aa)
    B=b.aa*(q*q*b.bb - 2*p*q*b.ab+p*p*b.aa)
    B>=0 || error("inconsistent moments")
    M,B
end
const RADIX=big(1)<<64
function _ceiling(B::BigInt)
    z=isqrt(B << 128)
    z*z==(B << 128) ? z : z+1
end
function signproof(stats::Vector{Bounds},p::Integer,q::Integer;mode=:blocks)
    !isempty(stats) && q>0 || throw(ArgumentError("invalid boundary"))
    mode in (:pooled,:blocks,:rawblocks,:single,:joint) || throw(ArgumentError("unsupported bound"))
    P=big(p);Q=big(q)
    b=foldl(+,stats;init=Bounds())
    M,B=_at(b,P,Q)
    if mode==:pooled
        return M*M>B ? Int(sign(M)) : 0
    end
    # Pooling may win only by the last rounding bit of the radical ceiling.
    if M*M>B; return Int(sign(M)); end
    bound=sum(t->_ceiling(last(_at(t,P,Q))),stats)
    if abs(M)*RADIX>bound; return Int(sign(M)); end
    (mode==:rawblocks) && return 0
    # Known +1 directions. The optional second direction is t*z-(w'z)*w.
    # Modes are cumulative so no valid earlier decision can be lost.
    m1,b1,t1=_compress(b,P,Q,false)
    if m1*m1>b1; return Int(sign(m1)); end
    mode==:single && return 0
    m2,b2,t2=_compress(b,P,Q,true)
    if m2*m2>b2; return Int(sign(m2)); end
    (mode==:joint || length(stats)==1) && return 0
    # Disjoint supports. Bound each 2*score separately in dyadic units;
    # no product of all block denominators.
    lo=big(0);hi=big(0)
    for part in stats
        C,E,T=_compress(part,P,Q,true)
        U=_ceiling(E)
        lo+=fld(C*RADIX-U,T)
        hi+=cld(C*RADIX+U,T)
    end
    lo>0 ? 1 : hi<0 ? -1 : 0
end

function _compress(b::Bounds,p::BigInt,q::BigInt,joint::Bool)
    M,B=_at(b,p,q)
    t=b.ww; c=b.wa; d=q*b.wb-p*c
    t==0 && return (M,B,big(1))
    m=t*M+c*d
    h=t*b.aa-c*c
    l=t*(q*q*b.bb-2*p*q*b.ab+p*p*b.aa)-d*d
    if joint
        u=t*b.zz-b.wz*b.wz
        u>=0 || error("invalid Gram determinant")
        if u>0
            e=t*b.za-b.wz*c
            f=t*(q*b.zb-p*b.za)-b.wz*d
            m=u*m+e*f
            h=u*h-e*e
            l=u*l-f*f
            t=t*u
        end
    end
    h>=0 && l>=0 || error("invalid Gram minors")
    (m,h*l,t)
end

function interval_status(stats::Vector{Bounds},k::Integer,digits::Int,xscale::Integer,yscale::Integer;mode=:blocks)
    0<=digits<=12 && xscale>0 && yscale>0 || throw(ArgumentError("invalid units or digits"))
    q=2*big(10)^digits*xscale
    lo=signproof(stats,(2*big(k)-1)*yscale,q;mode)
    hi=signproof(stats,(2*big(k)+1)*yscale,q;mode)
    lo==1 && hi == -1 ? :certified : lo == -1 || hi == 1 ? :contradicted : :inconclusive
end

"""
    VerifiedEconometrics.certify_at(workspace, k, digits; scale=4096)

Check the decimal claim `k / 10^digits` at one positive integer witness
scale. Returns the same status values as [`certify`](@ref). Use a larger
scale or the automatic scale ladder if the result is inconclusive.
"""
function certify_at(s::Sketch,k::Integer,digits::Int;scale::Integer=4096)
    0<=digits<=12 || throw(ArgumentError("0 to 12 decimal places"))
    _same(s)
    if !s.graph.identified
        return (;status=:unidentified,pooled=:unidentified,rawblocks=:unidentified,single=:unidentified,joint=:unidentified,claim=big(k),digits,evidence=nothing)
    end
    ev=_evidence(s,scale)
    p=s.panel
    status=interval_status(ev.stats,k,digits,p.xscale,p.yscale)
    pooled=interval_status(ev.stats,k,digits,p.xscale,p.yscale;mode=:pooled)
    rawblocks=interval_status(ev.stats,k,digits,p.xscale,p.yscale;mode=:rawblocks)
    single=interval_status(ev.stats,k,digits,p.xscale,p.yscale;mode=:single)
    joint=interval_status(ev.stats,k,digits,p.xscale,p.yscale;mode=:joint)
    (;status,pooled,rawblocks,single,joint,claim=big(k),digits,evidence=ev)
end
"""
    VerifiedEconometrics.certify(panel_or_workspace, k, digits; scales=...)

Test whether the absorbed slope lies strictly within half a final decimal
unit of `k / 10^digits`. Read `result.status` as `:certified`, `:contradicted`,
`:inconclusive` (including ties) or `:unidentified` (no residual variation).
The first decisive scale wins. Pass the result to [`writecertificate`](@ref)
with the same workspace to export its evidence.
"""
function certify(s::Sketch,k::Integer,digits::Int;scales=(16,256,4096,65536,1048576,16777216,1073741824))
    isempty(scales) && throw(ArgumentError("empty scale ladder"))
    lastres=nothing
    for S in scales
        lastres=certify_at(s,k,digits;scale=S)
        lastres.status != :inconclusive && break
    end
    lastres
end
certify(p::FEPanel,k::Integer,digits::Int;kwargs...)=certify(prepare(p),k,digits;kwargs...)

"""
    writecertificate(path, datafile, workspace, result)

Write VE2 evidence to a new file after matching the integer rows in
`datafile` against the workspace. Pass a result computed from that workspace.
The auditor must supply the data, units, effects and decimal claim separately.
This format is independent of the VE1 replay used by [`proveplan`](@ref).
"""
function writecertificate(path,datafile,s::Sketch,res)
    p=s.panel; g=s.graph
    _same(s)
    content=loadpanel(datafile;xscale=p.xscale,yscale=p.yscale,effects=p.effects)
    all(getfield(content,i)==getfield(p,i) for i in (:x,:y,:firm,:period)) ||
        throw(ArgumentError("data do not match estimation rows"))
    hash=open(io->bytes2hex(sha256(io)),datafile)
    _publish(path) do io
        kind=g.identified ? "reflect" : "alias"
        S=g.identified ? res.evidence.scale : 1
        println(io,join(("VE2",kind,string(p.effects),length(p.x),p.xscale,p.yscale,S,hash),','))
        if g.identified
            ev=res.evidence
            for i in eachindex(p.x)
                a=g.left[i];b=g.right[i]
                println(io,s.blocks[i],',',ev.ax[a],',',ev.ax[b],',',ev.ay[a],',',ev.ay[b],',',ev.w[i],',',ev.z[i])
            end
        else
            for i in eachindex(p.x)
                t=p.effects===:firm ? 0 : p.period[i]
                println(io,g.firm_potential[p.firm[i]],',',g.time_potential[t])
            end
        end
    end
    path
end
