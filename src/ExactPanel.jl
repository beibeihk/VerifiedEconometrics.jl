# Exact absorption for designs where one sweep is verifiably sufficient.
# Small general designs use rank-revealing rational elimination instead.
export highdimfit, exactfit, balancedfit
const _VEQ = Rational{BigInt}

function _integerlift(A)
    den = big(1)
    for x in A
        (x isa Union{Integer,Rational,AbstractFloat} && isfinite(x)) ||
            throw(ArgumentError("expected finite numbers"))
        if !(x isa Integer)
            den = lcm(den,denominator(_VEQ(x)))
        end
    end
    den == 1 && return BigInt.(A),den
    M = Matrix{BigInt}(undef,size(A))
    for i in eachindex(A)
        v=_VEQ(A[i])
        M[i]=numerator(v)*div(den,denominator(v))
    end
    M,den
end

# Cohorts are implicit connected blocks. Every individual must be observed
# at the same distinct times and each second FE must be a cohort-time cell.
function _ve_times(fe,times)
    length(fe)==2 || throw(ArgumentError("unit trends require two effects"))
    f,h=fe
    length(times)==length(f.id) && all(t->t isa Integer,times) ||
        throw(ArgumentError("give one integer period per observation"))
    tvals=sort!(unique(big.(times)))
    T=length(tvals)
    T>=3 && all(==(T),f.count) || throw(ArgumentError("a balanced panel is required"))
    seen=Set{Tuple{Int,BigInt}}()
    stamp=Dict{Int,BigInt}()
    profiles=[Int[] for _ in f.count]
    for i in eachindex(times)
        v=(f.id[i],big(times[i]))
        v in seen && throw(ArgumentError("repeated unit-period"))
        push!(seen,v)
        get!(stamp,h.id[i],v[2])==v[2] || throw(ArgumentError("effect 2 must be cohort × period"))
        push!(profiles[f.id[i]],h.id[i])
    end
    owner=Dict{Int,Int}()
    for (i,cells) in enumerate(profiles)
        sort!(cells)
        for cell in cells
            profiles[get!(owner,cell,i)]==cells || throw(ArgumentError("changing group assignments"))
        end
    end
    center=sum(tvals)
    c=T .* big.(times) .- center
    C=sum(abs2,T .* tvals .- center)
    c,C
end

function _ve_absorb!(A,fe,c,C)
    # The residual must be orthogonal to every absorbed column after one pass.
    n,p=size(A)
    for (index,f) in pairs(fe)
        weights=foldl(lcm,f.count;init=big(1))
        nd=[div(weights,v) for v in f.count]
        trend=index==1 && c!==nothing
        for a in eachcol(A)
            totals=zeros(BigInt,length(f.count))
            trends=trend ? zeros(BigInt,length(f.count)) : nothing
            for i in 1:n
                j=f.id[i]
                totals[j]+=a[i]
                if trend; trends[j]+=c[i]*a[i]; end
            end
            for i in 1:n
                j=f.id[i]
                a[i]=weights*a[i]-totals[j]*nd[j]
                if trend; a[i]=C*a[i]-weights*trends[j]*c[i]; end
            end
        end
    end
    _ve_orthogonal(A,fe,c)
end

function _ve_orthogonal(A,fe,c)
    for (index,f) in pairs(fe), a in eachcol(A)
        sums=zeros(BigInt,length(f.count))
        for i in eachindex(a)
            sums[f.id[i]]+=a[i]
        end
        all(iszero,sums) || return false
        if index==1 && c!==nothing
            for i in eachindex(a)
                sums[f.id[i]]+=a[i]*c[i]
            end
            all(iszero,sums) || return false
        end
    end
    true
end

function _ve_dense(A,fe)
    # Determine an independent subset of indicators by exact Schur pivots.
    n=size(A,1)
    m=sum(f->length(f.count),fe)
    m<=180 && n*m<=2_000_000 ||
        throw(ArgumentError("exact fallback too large; use highdimfit on irregular designs"))
    D=zeros(Int,n,m)
    a=0
    for f in fe
        for i in 1:n
            D[i,a+f.id[i]]=1
        end
        a+=length(f.count)
    end
    H=_VEQ.(D'*D)
    keep=Int[]
    for j in 1:m
        H[j,j]==0 && continue
        push!(keep,j)
        for k in j+1:m
            H[k,j]==0 && continue
            v=H[k,j]/H[j,j]
            for l in j+1:m
                H[k,l]-=v*H[j,l]
            end
        end
    end
    B=BigInt.(D[:,keep])
    sol=(_VEQ.(B'*B))\_VEQ.(B'*A)
    U,d=_integerlift(sol)
    R=d.*A-B*U
    _ve_orthogonal(R,fe,nothing) || error("dummy projection failed")
    R
end

function _ve_input(y,X,fes,cluster)
    n,p=size(X)
    length(y)==n && n>0 && p>0 || throw(DimensionMismatch("nonempty y and X required"))
    Base.require_one_based_indexing(y,X)
    fes isa Tuple && !isempty(fes) || throw(ArgumentError("fes must be a nonempty tuple"))
    fe,cl,rows=_hd_design(fes,cluster,n)
    length(cl.count)>1 || throw(ArgumentError("at least two clusters required"))
    fe,cl,rows
end

"""Exact multi-regressor FWL and one-way CR1. Floats are interpreted as stored binary values.
Large problems must pass the exact group-orthogonality test. trend specifies the integer
time index for unit-specific slopes on a balanced unit by cohort-time design."""
function exactfit(y::AbstractVector, X::AbstractMatrix; fes,cluster,trend=nothing)
    fe,cl,rows=_ve_input(y,X,fes,cluster)
    n=length(rows);p=size(X,2); G=length(cl.count)
    trend!==nothing && (length(trend)!=length(y) || n!=length(y)) &&
        throw(ArgumentError("trends require complete rows"))
    c,C=trend===nothing ? (nothing,nothing) : _ve_times(fe,trend)
    dof=_hd_dof(fe,cl)
    df_a=dof.df_a+(c===nothing ? 0 : length(fe[1].count))
    K=p+df_a+dof.nested_adj
    n>K || throw(ArgumentError("insufficient residual degrees of freedom"))
    # Lift separately to avoid promoting integers to Float64 during hcat.
    Xi,xs=_integerlift(X)
    yi,ys=_integerlift(reshape(y,:,1))
    common=lcm(xs,ys)
    A=hcat(Xi[rows,:].*div(common,xs),yi[rows,:].*div(common,ys))
    M=copy(A)
    onepass=_ve_absorb!(M,fe,c,C)
    if !onepass
        c===nothing || error("unit trend orthogonality failed")
        M=_ve_dense(A,fe)
    end
    # All columns share a scale. This cancels in beta and in each cluster influence.
    R=view(M,:,1:p)
    gram=R'*R
    rhs=R'*view(M,:,p+1)
    bread=try
        inv(_VEQ.(gram))
    catch err
        err isa SingularException || err isa ZeroPivotException || rethrow()
        throw(ArgumentError("regressors not jointly identified"))
    end
    coef=bread*rhs
    gram*coef==rhs || error("normal equations failed")
    b,d=_integerlift(reshape(coef,:,1))
    residual=d.*view(M,:,p+1)-R*vec(b)
    scores=zeros(BigInt,G,p)
    for col in 1:p, i in 1:n
        scores[cl.id[i],col]+=R[i,col]*residual[i]
    end
    all(iszero,sum(scores;dims=1)) || error("cluster scores do not sum to zero")
    cr1=(big(G)*(n-1))//(big(G-1)*(n-K))
    uncorrected=(bread*(scores'*scores)*bread)./(d*d)
    vcov=cr1.*uncorrected
    se=[Float64(sqrt(BigFloat(v))) for v in diag(vcov)]
    (;coef,vcov,se,rows,nobs=n,nclusters=G,k=p,df_a,denominator=n-K,
      cr1,uncorrected,gram,rhs,scores,score_den=d,onepass,nested_adj=dof.nested_adj)
end

"""Fast balanced-panel unit trends with a unit FE and a cohort × time FE.
A period label must represent the same scalar value for every unit."""
function balancedfit(y::AbstractVector,X::AbstractMatrix;fes,cluster,trend,tol=1e-12,maxiter=10000)
    fe,cl,rows=_ve_input(y,X,fes,cluster)
    n=length(rows)
    n==length(y) || throw(ArgumentError("trends require complete rows"))
    c,C=_ve_times(fe,trend)
    weights=Float64.(c)./sqrt(Float64(C))
    y1=map(_hd_value,y)
    X1=map(_hd_value,X)
    for a in (y1,eachcol(X1)...)
        totals=zeros(Float64,length(fe[1].count))
        for i in 1:n
            totals[fe[1].id[i]]+=weights[i]*a[i]
        end
        for i in 1:n
            a[i]-=weights[i]*totals[fe[1].id[i]]
        end
    end
    fit=highdimfit(y1,X1;fes,cluster,tol,maxiter)
    extra=length(fe[1].count)
    denominator=fit.denominator-extra
    denominator>0 || throw(ArgumentError("insufficient residual degrees of freedom"))
    ratio=fit.denominator/denominator
    merge(fit,(;vcov=fit.vcov.*ratio,se=fit.se.*sqrt(ratio),denominator,
                cr1=fit.cr1*ratio,df_a=fit.df_a+extra,trend_df=extra))
end
