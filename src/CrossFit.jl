# Exact PLR-DML2. Linear/ridge learners admit small, checkable certificates:
# one pair of coefficient vectors per training fold, no training trace needed.
using LinearAlgebra: det
export dmlfit, checkdml

const _DmlQ = Rational{BigInt}
const _DmlModel = @NamedTuple{fold::Int, train::Vector{Int}, test::Vector{Int},
                              by::Vector{_DmlQ}, bd::Vector{_DmlQ}}
const _DmlResult = @NamedTuple{
    X::Matrix{_DmlQ}, fold::Vector{Int}, cluster::Vector{Int},
    lambda::_DmlQ, correction::Symbol, models::Vector{_DmlModel},
    yhat::Vector{_DmlQ}, dhat::Vector{_DmlQ}, uy::Vector{_DmlQ}, ud::Vector{_DmlQ},
    numerator::_DmlQ, denominator::_DmlQ, beta::_DmlQ, scores::Vector{_DmlQ},
    clusters::Vector{Int}, cluster_scores::Vector{_DmlQ}, influence::Vector{_DmlQ},
    factor::_DmlQ, variance::_DmlQ, se::Float64}

_dml_require(ok, msg) = ok === true || throw(ArgumentError("DML requires: $msg"))
_dml_ensure(ok, msg) = ok === true || throw(ArgumentError("DML ensures: $msg"))

function _dml_q(x)
    _dml_require(x isa Union{Integer,Rational} && !(x isa Bool) && isfinite(x),
                 "finite integer or rational data and penalty")
    _DmlQ(x)
end

function _dml_label(x)
    _dml_require(x isa Integer && !(x isa Bool) && typemin(Int) <= x <= typemax(Int),
                 "integer fold and cluster labels within the Int range")
    Int(x)
end

function _dml_input(y,d,X,fold,cluster,lambda,correction)
    _dml_require(all(x -> x isa AbstractVector, (y,d,fold,cluster)), "vectors y, d, fold, cluster")
    _dml_require(X isa Union{AbstractVector,AbstractMatrix}, "X as vector or matrix")
    Base.require_one_based_indexing(y,d,X,fold,cluster)
    n = length(y)
    length(d) == size(X,1) == length(fold) == length(cluster) == n ||
        throw(DimensionMismatch("DML requires one row per observation"))
    _dml_require(correction === :cr0 || correction === :cr1, "correction=:cr0 or :cr1")
    penalty = _dml_q(lambda)
    _dml_require(penalty >= 0, "nonnegative ridge penalty")
    f = Int[_dml_label(x) for x in fold]
    c = Int[_dml_label(x) for x in cluster]
    labels = sort!(unique(f))
    _dml_require(length(labels) >= 2 && labels == 1:length(labels),
                 "nonempty folds numbered 1 through K, K ≥ 2")
    owners = Dict{Int,Int}()
    for i in 1:n
        _dml_require(get!(owners,c[i],f[i]) == f[i], "cluster $(c[i]) split between folds")
    end
    # A whole-cluster split into at least two nonempty folds also implies G ≥ 2.
    x = X isa AbstractVector ? reshape(_DmlQ[_dml_q(t) for t in X],n,1) :
        _DmlQ[_dml_q(X[i,j]) for i in 1:n, j in axes(X,2)]
    (; y=_DmlQ[_dml_q(t) for t in y], d=_DmlQ[_dml_q(t) for t in d],
       X=x, W=hcat(ones(_DmlQ,n),x), fold=f, cluster=c, lambda=penalty,
       correction, labels, clusters=sort!(collect(keys(owners))))
end

# Only this display field uses floating point. Scale first to avoid overflowing
# or underflowing a variance whose square root fits in a Float64.
function _dml_se(v)
    iszero(v) && return 0.0
    a,b = numerator(v),denominator(v)
    e = fld(ndigits(a,base=2)-ndigits(b,base=2),2)
    m = (a << max(-2e,0)) // (b << max(2e,0))
    se = ldexp(sqrt(Float64(m)),e)
    _dml_require(isfinite(se) && se > 0, "representable positive Float64 standard error")
    se
end

function _dml_fit(a)
    (;y,d,X,W,fold,cluster,lambda,correction,clusters) = a
    models = _DmlModel[]
    yhat,dhat = similar(y),similar(d)
    for k in a.labels
        train,test = findall(!=(k),fold),findall(==(k),fold)
        T = W[train,:]
        H = T' * T
        for j in 2:size(H,1)
            H[j,j] += lambda
        end
        _dml_require(!iszero(det(H)), "singular training design at fold $k")
        B = H \ (T' * hcat(y[train],d[train]))
        by,bd = B[:,1],B[:,2]
        push!(models,(;fold=k,train,test,by,bd))
        yhat[test] = W[test,:]*by
        dhat[test] = W[test,:]*bd
    end
    uy,ud = y-yhat,d-dhat
    numerator,denominator = sum(ud .* uy),sum(abs2,ud)
    _dml_require(denominator > 0, "positive residual treatment variation")
    beta = numerator/denominator
    scores = ud .* (uy - beta*ud)
    totals = Dict(g => zero(_DmlQ) for g in clusters)
    for i in eachindex(scores)
        totals[cluster[i]] += scores[i]
    end
    cluster_scores = [totals[g] for g in clusters]
    influence = cluster_scores ./ denominator
    G = length(clusters)
    factor = correction === :cr1 ? big(G)//(G-1) : one(_DmlQ)
    variance = factor * sum(abs2,influence)
    (;X,fold,cluster,lambda,correction,models,yhat,dhat,uy,ud,numerator,denominator,
      beta,scores,clusters,cluster_scores,influence,factor,variance,se=_dml_se(variance))
end

# Verify the certificate by substitution, without rerunning a learner or taking
# candidate-supplied train/test indices as authoritative.
function _dml_verify(a,r)
    _dml_ensure(r isa _DmlResult, "expected canonical named tuple and exact field types")
    (;y,d,W,fold,cluster,clusters) = a
    n,p = size(W)
    _dml_ensure(r.X == a.X && r.fold == fold && r.cluster == cluster &&
                r.lambda == a.lambda && r.correction === a.correction, "input or policy changed")
    _dml_ensure(length(r.models) == length(a.labels), "one model per fold")
    _dml_ensure(all(v -> length(v) == n,(r.yhat,r.dhat,r.uy,r.ud,r.scores)), "row coverage")
    for k in a.labels
        m = r.models[k]
        train = [i for i in 1:n if fold[i] != k]
        test = [i for i in 1:n if fold[i] == k]
        _dml_ensure(m.fold == k && m.train == train && m.test == test, "partition at fold $k")
        _dml_ensure(length(m.by) == length(m.bd) == p, "coefficient count at fold $k")
        _dml_ensure(all(isfinite,m.by) && all(isfinite,m.bd), "finite model at fold $k")
        # For lambda>0 the only unpenalized column is the nonempty intercept.
        if iszero(a.lambda)
            gram = [sum(W[i,j]*W[i,h] for i in train) for j in 1:p,h in 1:p]
            _dml_ensure(det(gram) > 0, "nonunique training solution at fold $k")
        end
        for (name,z,b,hats,u) in ((:y,y,m.by,r.yhat,r.uy),(:d,d,m.bd,r.dhat,r.ud))
            prediction(i) = sum(W[i,j]*b[j] for j in 1:p)
            residual = [z[i] - prediction(i) for i in train]
            for j in 1:p
                lhs = sum(W[i,j]*residual[t] for (t,i) in enumerate(train))
                rhs = j == 1 ? zero(_DmlQ) : a.lambda*b[j]
                _dml_ensure(lhs == rhs, "$name training moment at fold $k column $j")
            end
            for i in test
                h = prediction(i)
                _dml_ensure(hats[i] == h && u[i] == z[i]-h, "$name holdout row $i")
            end
        end
    end
    A = sum(r.ud[i]*r.uy[i] for i in 1:n)
    B = sum(r.ud[i]^2 for i in 1:n)
    _dml_ensure(r.numerator == A && r.denominator == B && B > 0 && B*r.beta == A, "DML2 root")
    for i in 1:n
        _dml_ensure(r.scores[i] == r.ud[i]*(r.uy[i]-r.beta*r.ud[i]), "score at row $i")
    end
    G = length(clusters)
    _dml_ensure(r.clusters == clusters && length(r.cluster_scores) == length(r.influence) == G,
                "cluster coverage")
    for (j,g) in enumerate(clusters)
        total = sum(r.scores[i] for i in 1:n if cluster[i] == g)
        _dml_ensure(r.cluster_scores[j] == total && r.influence[j]*B == total,
                    "cluster contribution $g")
    end
    _dml_ensure(iszero(sum(r.cluster_scores)), "pooled score")
    _dml_ensure(a.correction === :cr1 ? r.factor*(G-1) == G : r.factor == 1, "correction")
    _dml_ensure(r.variance * B^2 == r.factor * sum(abs2,r.cluster_scores), "variance")
    _dml_ensure(isequal(r.se,_dml_se(r.variance)), "standard error")
    true
end

"""
    dmlfit(y,d,X,fold; cluster=1:length(y), lambda=0, correction=:cr1)

Exact partially linear DML2 with one preassigned, whole-cluster split.
Use integer or rational columns, X without intercept, folds 1:K. Each training
loss is a sum of squares plus lambda times the squared slopes. CR1 here means
G/(G-1) times the sum of squared cluster contributions; CR0 omits this factor.
The returned se is a display approximation. The variance is exact.
"""
function dmlfit(y,d,X,fold; cluster=1:length(y), lambda=0, correction=:cr1)
    a = _dml_input(y,d,X,fold,cluster,lambda,correction)
    r = _dml_fit(a)
    _dml_verify(a,r)
    r
end

"""
    checkdml(y,d,X,fold,r; cluster=1:length(y), lambda=0, correction=:cr1)

Verify a candidate from independently supplied data and policy. Check each
training normal equation, held-out prediction, DML2 moment and cluster score.
Return true on success, otherwise throw a diagnostic exception.
"""
function checkdml(y,d,X,fold,r; cluster=1:length(y), lambda=0, correction=:cr1)
    _dml_verify(_dml_input(y,d,X,fold,cluster,lambda,correction),r)
end
