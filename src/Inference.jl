using StatsFuns: tdistccdf, tdistinvcdf
export clusterinfer, certifycell

"""Two-sided t inference with one cluster dimension. Returns missing for zero
variance, including coefficients whose variance is zero in exact arithmetic."""
function clusterinfer(fit;level=0.95)
    isfinite(level) && 0<level<1 || throw(ArgumentError("invalid interval level"))
    df=min(fit.nclusters-1,fit.denominator)
    df>=1 || throw(ArgumentError("no t degrees of freedom"))
    tcrit=tdistinvcdf(df,(1+Float64(level))/2)
    isfinite(tcrit) || throw(ArgumentError("level outside representable range"))
    b=Float64.(fit.coef)
    se=fit.se
    t=[s>0 ? v/s : missing for (v,s) in zip(b,se)]
    p=[ismissing(x) ? missing : 2tdistccdf(df,abs(x)) for x in t]
    lo=[s>0 ? v-tcrit*s : missing for (v,s) in zip(b,se)]
    hi=[s>0 ? v+tcrit*s : missing for (v,s) in zip(b,se)]
    (;df,level,tcrit,coef=b,se,t,p,lo,hi)
end

function _ve_literal(value::AbstractString)
    occursin(r"^[+-]?[0-9]{1,80}(?:\.[0-9]{1,15})?\z",value) ||
        throw(ArgumentError("use a signed decimal string with a leading digit and at most 15 places"))
    k=parse(BigInt,replace(value,"."=>""))
    pos=findfirst(==('.'),value)
    base=big(10)^(pos===nothing ? 0 : length(value)-pos)
    k,base
end
_ve_check(lo,hi) = lo>0 && hi>0 ? :certified : lo<0 || hi<0 ? :contradicted : :inconclusive

"""Check literal beta and SE cells against a fit from exactfit. Compare
the SE by squaring strict rational endpoints. The returned integer arguments
are the inputs to Cluster.betaAccepts and Cluster.accepts in Lean."""
function certifycell(fit,j::Integer,beta::AbstractString,se::AbstractString)
    eltype(fit.coef)==_VEQ && eltype(fit.vcov)==_VEQ ||
        throw(ArgumentError("use exactfit for strict cell certification"))
    1<=j<=length(fit.coef) || throw(BoundsError(fit.coef,j))
    bm,bs=_ve_literal(beta)
    sm,ss=_ve_literal(se)
    sm>=0 || throw(ArgumentError("a standard error cannot be negative"))
    n,g=fit.nobs,fit.nclusters
    K=n-fit.denominator
    1<g<=n && 0<K<n || throw(ArgumentError("invalid CR1 counts"))
    b=fit.coef[j]
    B=numerator(b);D=denominator(b)
    bv=_ve_check(2bs*B-(2bm-1)*D,(2bm+1)*D-2bs*B)
    v=fit.uncorrected[j,j]
    v>=0 || throw(ArgumentError("negative variance"))
    A=denominator(v); Q=numerator(v)*A
    u=g*Q*(n-1); h=A^2*(g-1)*(n-K)
    u//h==fit.vcov[j,j] || throw(ArgumentError("inconsistent CR1 moments"))
    sv=_ve_check(sm==0 ? one(BigInt) : (2ss)^2*u-(2sm-1)^2*h,(2sm+1)^2*h-(2ss)^2*u)
    (;beta=bv,se=sv,beta_terms=(B,D,bm,bs),se_terms=(n,g,K,A,Q,sm,ss))
end

export compatible_dof
"""Integer CR1 parameter counts K consistent with every displayed SE.
The unadjusted variance, N and G stay fixed. Strict inequalities exclude ties.
This is an identification set, not an estimate of the author's software options."""
function compatible_dof(fit,indices,printed)
    length(indices)==length(printed)>0 || throw(DimensionMismatch("give paired indices and printed SEs"))
    n=fit.nobs; g=fit.nclusters
    lower=big(1);upper=big(n-1)
    for (j,literal) in zip(indices,printed)
        m,base=_ve_literal(literal)
        m>=0 || throw(ArgumentError("a standard error cannot be negative"))
        v=fit.uncorrected[j,j]
        v isa _VEQ && v>=0 || throw(ArgumentError("exact variance required"))
        factor=v*(2base)^2*g*(n-1)/(g-1)
        if m>0
            lower=max(lower,floor(BigInt,n-factor/(2m-1)^2)+1)
        end
        upper=min(upper,ceil(BigInt,n-factor/(2m+1)^2)-1)
    end
    lower>upper ? (1:0) : (Int(lower):Int(upper))
end
