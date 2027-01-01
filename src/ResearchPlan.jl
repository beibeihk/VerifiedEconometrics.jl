# Narrow, data-only interface for model proposals. No eval, source code or model
# downloads. Names and roles survive in the signed-off specification.
using SHA: sha256
export ResearchPlan, planprompt, proposeplan, planid, runplan, writeaudit

const _schemas = (
    did=(:y,:id,:time,:cohort,:events,:controls,:composition,:scale,:cluster,:correction),
    iv=(:y,:d,:z,:x,:intercept,:cluster,:correction),
    dml=(:y,:d,:x,:fold,:lambda,:cluster,:correction))
const _roles = (did=(:y,:id,:time,:cohort), iv=(:y,:d,:z,:x), dml=(:y,:d,:x,:fold))
_planrequire(ok, msg) = ok === true || throw(ArgumentError("contract: " * msg))
_goodname(x) = occursin(r"^[A-Za-z_][A-Za-z_0-9]{0,62}\z", x)
function _planfields(line)
    _planrequire(isascii(line) && 0 < ncodeunits(line) <= 4096, "expected one short ASCII plan")
    words=split(line, ' '; keepempty=true)
    _planrequire(first(words) in ("iv","did","dml"), "expected iv, did or dml")
    kind=Symbol(first(words))
    schema=_schemas[kind]
    _planrequire(length(words)==1+length(schema), "missing or extra field")
    opts=map(schema,Tuple(words[2:end])) do key,word
        pair=split(word,'=';keepempty=true)
        _planrequire(length(pair)==2 && first(pair)==string(key) && !isempty(last(pair)),
                     "expected $(key)= in canonical order")
        String(last(pair))
    end
    o=NamedTuple{schema}(opts)
    names=String[]
    for role in _roles[kind]
        v=o[role]
        kind==:iv && role==:x && v=="-" && continue
        cols=split(v,',';keepempty=true)
        multi=(role==:x || (kind==:iv && role in (:d,:z)))
        _planrequire((multi || length(cols)==1) && all(_goodname,cols), "invalid $role column(s)")
        append!(names,cols)
    end
    _planrequire(allunique(names) && _goodname(o.cluster), "reused role or invalid cluster")
    if o.cluster in names
        _planrequire(kind==:did && o.cluster==o.id, "cluster must be a distinct label column or DID unit")
    else
        push!(names,o.cluster)
    end
    _planrequire(o.correction in ("cr0","cr1"), "unknown correction")
    function number(s)
        n=tryparse(Int64,s)
        _planrequire(n!==nothing && string(n)==s,"expected canonical integer")
        n
    end
    if kind==:did
        e=number.(split(o.events,',';keepempty=true))
        _planrequire(any(!=(-1),e) && o.controls in ("never","notyet") &&
                     o.composition in ("common","available"),"invalid DID design")
        EventContract(events=e,controls=Symbol(o.controls),composition=Symbol(o.composition),scale=number(o.scale))
    elseif kind==:iv
        _planrequire(o.intercept in ("0","1"),"intercept must be 0 or 1")
    else
        _planrequire(number(o.lambda)>=0,"negative ridge penalty")
    end
    kind,o,Tuple(Symbol.(names))
end

"""Immutable, closed-schema proposal. Construction validates every field."""
struct ResearchPlan
    text::String
    function ResearchPlan(text::AbstractString)
        s=String(text)
        _planfields(s)
        new(s)
    end
end

"""Prepare a model instruction. Only the request and column names leave the caller."""
function planprompt(request::AbstractString, columns)
    names=String.(collect(columns))
    _planrequire(!isempty(names) && all(_goodname,names) && allunique(names),"column names")
    """Translate the research request to exactly ONE ASCII line, in the indicated order.
Return REFUSE if roles or choices are ambiguous or unsupported. Never emit code.
Use only listed columns. The three syntax examples (substitute actual choices) are:
did y=y id=id time=t cohort=g events=-1,0,1 controls=notyet composition=available scale=1 cluster=id correction=cr1
iv y=y d=d z=z1,z2 x=- intercept=1 cluster=c correction=cr1
dml y=y d=d x=x fold=f lambda=0 cluster=c correction=cr1
For DID allow never or notyet, available or common, integer ticks per unit, and -1 as reference.
For IV use comma-separated d,z and x, '-' for no controls, intercept 0 or 1.
DML has one d, comma-separated x, fixed folds, integer nonnegative ridge penalty.
Use cr0 or cr1. Use a distinct cluster column except DID may cluster by id.
Columns: $(join(names,','))
Request: $request"""
end

"""An agent is a callable prompt -> text. Its output is a draft, never executable code."""
function proposeplan(agent,request::AbstractString,columns)
    names=collect(columns)
    reply=agent(planprompt(request,names))
    _planrequire(reply isa AbstractString, "agent must return text")
    plan=ResearchPlan(strip(reply))
    _,_,cols=_planfields(plan.text)
    _planrequire(all(in(Symbol.(names)),cols), "unknown column in proposed plan")
    plan
end

function _freezeplan(plan::ResearchPlan, table::NamedTuple)
    kind,o,cols=_planfields(plan.text)
    _planrequire(all(c->haskey(table,c) && table[c] isa AbstractVector,cols),"missing vector column")
    n=length(table[first(cols)])
    _planrequire(n>0 && all(c->length(table[c])==n,cols),"empty or ragged input")
    data=NamedTuple{cols}(map(c->Int64[_event_i64(x,string(c)) for x in table[c]],cols))
    io=IOBuffer()
    println(io,"VE1")
    println(io,plan.text)
    println(io,join(cols,","))
    for i in 1:n
        println(io,join((data[c][i] for c in cols),","))
    end
    raw=String(take!(io))
    (;kind,o,data,raw,key=bytes2hex(sha256(raw)))
end

"""Hash of canonical plan, selected integer columns and their row order, before estimation."""
planid(plan::ResearchPlan,table::NamedTuple)=_freezeplan(plan,table).key

# Immutable receipt. Candidate arrays may be edited for exploration after fitting;
# the original export bytes are frozen separately.
struct _ResearchRun{T}
    id::String
    fit::T
    evidence::String
end
_qstr(x)=string(numerator(x),"/",denominator(x))
function _auditbytes(raw,names,beta,clusters,U,V,factor)
    order=sortperm(clusters)
    _planrequire(length(names)==length(beta)==size(U,2) && size(U,1)==length(order)>=2 &&
                 allunique(clusters) && all(iszero,sum(U,dims=1)) && factor>0 &&
                 V==factor*(transpose(U)*U),"inconsistent influence or covariance")
    out=IOBuffer()
    print(out,raw)
    println(out,"--")
    println(out,"terms,",join(names,","))
    println(out,"beta,",join(_qstr.(beta),","))
    println(out,"factor,",_qstr(factor))
    for i in order
        println(out,"cluster,",clusters[i],",",join(_qstr.(U[i,:]),","))
    end
    for i in axes(V,1)
        println(out,"cov,",join(_qstr.(V[i,:]),","))
    end
    String(take!(out))
end

"""Execute a fixed contract. Supply the previously recorded planid as expect.
The output is a candidate until independently replayed."""
function runplan(plan::ResearchPlan,table::NamedTuple;expect=nothing)
    (;kind,o,data,raw,key)=_freezeplan(plan,table)
    _planrequire(expect===nothing || expect==key,"different design or input")
    col(x)=data[Symbol(x)]
    mat(x)=hcat((col(c) for c in split(x,','))...)
    y=col(o.y)
    cluster=col(o.cluster)
    correction=Symbol(o.correction)
    if kind==:did
        c=EventContract(events=parse.(Int64,split(o.events,',')),controls=Symbol(o.controls),
                        composition=Symbol(o.composition),scale=parse(Int64,o.scale))
        id=col(o.id)
        mapping=Dict(zip(id,cluster))
        _planrequire(all(mapping[i]==g for (i,g) in zip(id,cluster)),"unit changes cluster")
        r=runevent(c,id,col(o.time),col(o.cohort),y)
        q=eventinference(r;clusters=mapping,correction)
        names=["event:"*string(e) for e in q.events]
        bytes=_auditbytes(raw,names,q.estimates,q.clusters,q.scores,q.vcov,q.factor)
        return _ResearchRun(key,(;design=r,inference=q),bytes)
    elseif kind==:iv
        d,z=mat(o.d),mat(o.z)
        controls=o.x=="-" ? nothing : mat(o.x)
        intercept=o.intercept=="1"
        q=exactiv(y,d,z;controls,intercept,cluster,correction)
        checkiv(q,y,d,z;controls,intercept,cluster,correction)
        names=["d:"*s for s in split(o.d,',')]
        intercept && push!(names,"const")
        controls===nothing || append!(names,["x:"*s for s in split(o.x,',')])
        bytes=_auditbytes(raw,names,q.coef,q.clusters,q.influence,q.vcov,q.factor)
        return _ResearchRun(key,q,bytes)
    else
        d,x,f=col(o.d),mat(o.x),col(o.fold)
        lambda=parse(Int64,o.lambda)
        q=dmlfit(y,d,x,f;cluster,lambda,correction)
        checkdml(y,d,x,f,q;cluster,lambda,correction)
        bytes=_auditbytes(raw,["d:"*o.d],[q.beta],q.clusters,
                          reshape(q.influence,:,1),fill(q.variance,1,1),q.factor)
        return _ResearchRun(key,q,bytes)
    end
end

"""Write a new VE1 evidence file, including raw selected values. Never overwrite."""
function writeaudit(path::AbstractString,run::_ResearchRun)
    dir=dirname(abspath(path))
    tmp,io=mktemp(dir)
    try
        write(io,run.evidence)
        close(io)
        mv(tmp,abspath(path);force=false)
    finally
        isopen(io) && close(io)
        isfile(tmp) && rm(tmp)
    end
    path
end

export proveplan

"""
    proveplan(plan, table; expect, python=nothing, lean=false, out=nothing)

Recompute a locked design, replay the evidence in Python and return
`(; result, receipt, source)`. Use `lean=true` for a Lean 4.24.0 kernel check.
The default generates proof source and reports an unchecked proof.

The installed package resolves Python through CondaPkg on first replay unless
you supply a trusted executable via `python` or `VE_PYTHON`, in that order.
Set `out` to a new directory to retain the evidence, including raw observations.
"""
function proveplan(plan::ResearchPlan, table::NamedTuple; expect::AbstractString,
                   python=get(ENV,"VE_PYTHON",nothing), lean::Bool=false, out=nothing)
    run=runplan(plan,table;expect)
    isnothing(python) && (python = _managed_python())
    if python isa AbstractString && (isempty(python) || isnothing(Sys.which(python)))
        throw(ArgumentError("Cannot find Python for replay. Set VE_PYTHON or python= to a Python 3.11+ executable."))
    end
    script=joinpath(@__DIR__,"..","scripts","scoreproof.py")
    mktempdir() do folder
        evidence=joinpath(folder,"input.ve1")
        writeaudit(evidence,run)
        proofs=joinpath(folder,"proofs")
        cmd=`$python -E -B -S -X utf8 $script $evidence --expect $expect --out $proofs`
        lean && (cmd=`$cmd --lean`)
        receipt=read(cmd,String)
        source=read(joinpath(proofs,"Audit.lean"),String)
        if out!==nothing
            # All files contain or can disclose record-level information.
            mkdir(out)
            cp(evidence,joinpath(out,"input.ve1"))
            cp(proofs,joinpath(out,"proofs"))
        end
        (;result=run,receipt,source)
    end
end
