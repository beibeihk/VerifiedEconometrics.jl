# Explicit, immutable specification. Numbers below use exact integer ticks.
using SHA: sha256
export EventContract, EventViolation, checkevent, runevent, eventweights, writeevent, eventid

"""
    EventViolation(stage, clause, witness)

An event-study input or result failed a contract check. Inspect `stage` and
`clause` to locate the failed condition. The diagnostic `witness` may contain
data values and should be treated as confidential.
"""
struct EventViolation <: Exception
    stage::Symbol
    clause::Symbol
    witness::String
end
Base.showerror(io::IO, e::EventViolation) =
    print(io,"event contract [",e.stage,":",e.clause,"] ",e.witness)
_fail(stage,clause,why)=throw(EventViolation(stage,clause,string(why)))
_guard(ok,clause,why)=ok===true ? nothing : _fail(:ensures,clause,why)

"""
    EventContract(; events, controls=:notyet, composition=:available, scale=1,
                  min_treated=1, min_controls=1, require_supported=true)

Freeze a design before reading outcomes. Group minima apply to every included
cell. A failure never silently changes the eligible cohorts. Set
require_supported=false to retain an explicitly unsupported horizon.
"""
struct EventContract
    events::Tuple{Vararg{Int64}}
    controls::Symbol
    composition::Symbol
    scale::Int64
    min_treated::Int64
    min_controls::Int64
    require_supported::Bool
    function EventContract(;events,controls=:notyet,composition=:available,scale=1,
                           min_treated=1,min_controls=1,require_supported=true)
        events isa Union{Tuple,AbstractVector} || throw(ArgumentError("events must be a vector or tuple"))
        es=Tuple(_event_i64(e,"event") for e in events)
        !isempty(es) && allunique(es) || throw(ArgumentError("empty or repeated event"))
        controls in (:never,:notyet) || throw(ArgumentError("unknown controls"))
        composition in (:common,:available) || throw(ArgumentError("unknown composition"))
        s=_event_i64(scale,"scale")
        nt=_event_i64(min_treated,"min_treated")
        nc=_event_i64(min_controls,"min_controls")
        min(s,nt,nc)>0 && require_supported isa Bool || throw(ArgumentError("invalid coverage policy"))
        new(es,controls,composition,s,nt,nc,require_supported)
    end
end
_opts(c::EventContract)=(;events=collect(c.events),controls=c.controls,composition=c.composition,scale=c.scale)

function _inputs(id,time,cohort,y)
    try
        first(_event_panel(id,time,cohort,y))
    catch err
        err isa Union{ArgumentError,DimensionMismatch} || rethrow()
        _fail(:requires,:panel,sprint(showerror,err))
    end
end

function _canonical(c::EventContract,panel)
    p=IOBuffer();d=IOBuffer();k=IOBuffer()
    println(p,"id,time,cohort,y")
    for r in panel
        println(p,r.id,',',r.time,',',r.cohort,',',r.y)
    end
    println(d,"event,controls,composition,scale")
    for e in c.events
        println(d,e,',',c.controls,',',c.composition,',',c.scale)
    end
    println(k,"min_treated,min_controls,require_supported")
    println(k,c.min_treated,',',c.min_controls,',',Int(c.require_supported))
    (take!(p),take!(d),take!(k))
end
_digest(parts)=bytes2hex(sha256("VE-DID-1\n"*join((bytes2hex(sha256(x)) for x in parts),"\n")*"\n"))
"""Identifier of a normalized input and contract. Keep this separately from any proposed output."""
eventid(c::EventContract,id,time,cohort,y)=_digest(_canonical(c,_inputs(id,time,cohort,y)))

function _ensure(c,panel,r)
    _guard(isequal(panel,r.panel) && isequal(collect(c.events),r.events) &&
           (r.controls,r.composition,r.scale)==(c.controls,c.composition,c.scale),
           :binding,"input or design changed")
    lo,hi=extrema(z.time for z in panel)
    units=[(z.id,z.cohort) for z in panel if z.time==lo]
    outcomes=Dict((z.id,z.time)=>big(z.y) for z in panel)
    groups=sort!(unique([g for (i,g) in units if lo<=g<=hi]))
    _guard(length(r.cells)==length(groups)*length(c.events) && length(r.effects)==length(c.events),
           :coverage,"missing or extra event / cohort cell")
    # This checker traverses units, not the estimator's cohort suffix tables.
    shared=Set(groups)
    for (j,e) in enumerate(c.events), (k,g) in enumerate(groups)
        z=r.cells[(j-1)*length(groups)+k]
        t=big(g)+e; base=g-1
        ctx="event=$e cohort=$g"
        _guard((z.event,z.g,z.t,z.base)==(e,g,t,base),:coordinates,ctx)
        valid=lo<=base<=hi && lo<=t<=hi && e != -1
        nt=nc=0
        a=big(0); b=big(0)
        for (i,h) in units
            if h==g
                nt+=1
                valid && (a+=outcomes[(i,Int64(t))]-outcomes[(i,base)])
            elseif h==0 || (c.controls==:notyet && h>max(base,t))
                nc+=1
                valid && (b+=outcomes[(i,Int64(t))]-outcomes[(i,base)])
            end
        end
        state=e == -1 ? :reference : base<lo ? :no_base :
              !(lo<=t<=hi) ? :outside : nc==0 ? :no_controls : :ok
        _guard((z.nt,z.nc,z.status)==(nt,nc,state),:selection,"$ctx expected ($nt,$nc,$state)")
        if state===:ok
            mu=((a//nt)-(b//nc))/big(c.scale)
            _guard(z.estimate isa Rational && (z.a,z.b,z.estimate)==(a,b,mu),
                   :contrast,"$ctx expected $mu")
        else
            state!==:reference && delete!(shared,g)
            _guard(all(ismissing,(z.a,z.b,z.estimate)),:no_fabricated_value,ctx)
        end
    end
    for (j,e) in enumerate(c.events)
        take=Int64[]; W=0; total=big(0)//big(1)
        for (k,g) in enumerate(groups)
            z=r.cells[(j-1)*length(groups)+k]
            use=z.status===:ok && (c.composition===:available || g in shared)
            _guard(z.used===use,:composition,"event=$e cohort=$g expected used=$use")
            use || continue
            _guard(z.nt>=c.min_treated && z.nc>=c.min_controls,:minimum,
                   "event=$e cohort=$g observed nt=$(z.nt) nc=$(z.nc)")
            push!(take,g);W+=z.nt;total+=z.nt*z.estimate
        end
        q=r.effects[j]
        state=e == -1 ? :reference : W==0 ? :unsupported : :ok
        _guard(!c.require_supported || state!==:unsupported,:support,"event=$e has no usable cohort")
        _guard((q.event,q.status,q.weight)==(e,state,W) && q.cohorts==take,:aggregation,"event=$e")
        mu=W==0 ? missing : total/W
        _guard(isequal(q.estimate,mu) && (W==0 || q.estimate isa Rational),:effect,"event=$e expected $mu")
    end
    nothing
end

"""Recheck a candidate result against independently supplied input columns."""
function checkevent(c::EventContract,id,time,cohort,y,result)
    _ensure(c,_inputs(id,time,cohort,y),result)
    true
end

"""Run the kernel behind a requires/ensures boundary. The result remains a candidate for independent review."""
function runevent(c::EventContract,id,time,cohort,y;kernel=eventdid)
    panel=_inputs(id,time,cohort,y)
    opts=_opts(c)
    # No aliases to mutable caller data are passed to an alternative implementation.
    r=kernel([z.id for z in panel],[z.time for z in panel],
             [z.cohort for z in panel],[z.y for z in panel]; opts...)
    _ensure(c,panel,r)
    r
end

"""Return sparse signed weights on outcome *levels* in physical units.
The weights eliminate every individual intercept and every calendar shock.
Multiplying weight by ticks/scale and summing gives the exact reported effect."""
function eventweights(r,event::Integer)
    i=findfirst(==(event),r.events)
    isnothing(i) && throw(ArgumentError("unknown event"))
    effect=r.effects[i]
    effect.status===:ok || throw(ArgumentError("no weights for $(effect.status)"))
    lo=first(r.panel).time
    ids=[(z.id,z.cohort) for z in r.panel if z.time==lo]
    W=big(effect.weight)
    weights=Dict{Tuple{Int64,Int64},Rational{BigInt}}()
    zeroq=big(0)//big(1)
    for z in r.cells
        z.event==event && z.used || continue
        for (id,g) in ids
            if g==z.g
                w=1//W
            elseif g==0 || (r.controls===:notyet && g>max(z.t,z.base))
                w=(-big(z.nt))//(W*z.nc)
            else
                continue
            end
            for (key,v) in (((id,Int64(z.t)),w),((id,z.base),-w))
                weights[key]=get(weights,key,zeroq)+v
            end
        end
    end
    byunit=Dict{Int64,Rational{BigInt}}()
    bytime=Dict{Int64,Rational{BigInt}}()
    doty=zeroq
    trace=NamedTuple{(:id,:time,:weight),Tuple{Int64,Int64,Rational{BigInt}}}[]
    for z in r.panel
        w=get(weights,(z.id,z.time),zeroq)
        iszero(w) && continue
        push!(trace,(id=z.id,time=z.time,weight=w))
        byunit[z.id]=get(byunit,z.id,zeroq)+w
        bytime[z.time]=get(bytime,z.time,zeroq)+w
        doty+=w*z.y
    end
    _guard(all(iszero,values(byunit)) && all(iszero,values(bytime)) &&
           doty==effect.estimate*r.scale,:weights,"event=$event")
    trace
end

_eventfrac(v)=ismissing(v) ? ("NA","NA") : (numerator(v),denominator(v))
_eventval(v)=ismissing(v) ? "NA" : v
"""Publish normalized data and audit tables to a NEW directory. Contains raw outcomes.
Use the independent checker with a separately recorded eventid before sharing results."""
function writeevent(path::AbstractString,c::EventContract,id,time,cohort,y,r)
    panel=_inputs(id,time,cohort,y)
    _ensure(c,panel,r)
    parts=_canonical(c,panel)
    dest=abspath(path)
    (ispath(dest) || islink(dest)) && throw(ArgumentError("choose an unused output directory"))
    mktempdir(dirname(dest)) do temp
        for (name,bytes) in zip(("panel.csv","design.csv","policy.csv"),parts)
            write(joinpath(temp,name),bytes)
        end
        open(joinpath(temp,"cells.csv"),"w") do f
            println(f,"g,event,t,base,status,nt,nc,a,b,num,den,used")
            for z in r.cells
                println(f,join((z.g,z.event,z.t,z.base,z.status,z.nt,z.nc,_eventval(z.a),
                                _eventval(z.b),_eventfrac(z.estimate)...,Int(z.used)),','))
            end
        end
        open(joinpath(temp,"effects.csv"),"w") do f
            println(f,"event,status,num,den,weight,cohorts")
            for z in r.effects
                groups=isempty(z.cohorts) ? "-" : join(z.cohorts,"|")
                println(f,join((z.event,z.status,_eventfrac(z.estimate)...,z.weight,groups),','))
            end
        end
        open(joinpath(temp,"weights.csv"),"w") do f
            println(f,"event,id,time,num,den")
            for z in r.effects
                z.status===:ok || continue
                for w in eventweights(r,z.event)
                    println(f,join((z.event,w.id,w.time,_eventfrac(w.weight)...),','))
                end
            end
        end
        mv(temp,dest;force=false)
    end
    _digest(parts)
end
export eventchange
"""
    eventchange(result, first_event, second_event)

Separate an observed change into a contrast on fixed treated cohorts and
fixed control sets, control turnover, and treated-cohort turnover, in that
order. Each cohort uses the intersection of controls across both horizons.
This arithmetic decomposition makes no identification or uncertainty claim.
"""
function eventchange(r,first_event::Integer,second_event::Integer)
    first_event!=second_event || throw(ArgumentError("use two distinct horizons"))
    function at(e)
        slot=findfirst(==(e),r.events)
        isnothing(slot) && throw(ArgumentError("unrequested event $e"))
        item=r.effects[slot]
        item.status===:ok || throw(ArgumentError("event $e is $(item.status)"))
        item
    end
    left,right=at(first_event),at(second_event)
    cohorts=intersect(left.cohorts,right.cohorts)
    isempty(cohorts) && throw(ArgumentError("no common supported cohort"))
    cells=Dict((z.g,z.event)=>z for z in r.cells if z.used)
    outcomes=Dict((z.id,z.time)=>big(z.y) for z in r.panel)
    lo=first(r.panel).time
    units=[(z.id,z.cohort) for z in r.panel if z.time==lo]
    weight=0
    pooled=steady=big(0)//1
    paths=NamedTuple[]
    for g in cohorts
        u=cells[(g,first_event)]; v=cells[(g,second_event)]
        cutoff=max(u.t,v.t,big(u.base))
        nt=nc=0
        a=big(0);b=big(0)
        for (i,h) in units
            delta=outcomes[(i,Int64(v.t))]-outcomes[(i,Int64(u.t))]
            if h==g
                a+=delta; nt+=1
            elseif h==0 || (r.controls===:notyet && h>cutoff)
                b+=delta; nc+=1
            end
        end
        # With absorbing treatment, the two comparison sets are nested.
        _guard(nt==u.nt==v.nt && nt>0 && nc==min(u.nc,v.nc) && nc>0,
               :overlap,"cohort=$g")
        stable=((a//nt)-(b//nc))/big(r.scale)
        varying=v.estimate-u.estimate
        push!(paths,(;g,nt,nc,stable,varying))
        pooled+=nt*varying; steady+=nt*stable
        weight+=nt
    end
    total=right.estimate-left.estimate
    within=steady/weight
    control_mix=pooled/weight-within
    cohort_mix=total-pooled/weight
    _guard(within+control_mix+cohort_mix==total,:decomposition,"components do not close")
    (;total,within,control_mix,cohort_mix,cohorts,weight,paths)
end
