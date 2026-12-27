# Exact two-stage least squares. No n-by-n projection is materialized.
using LinearAlgebra
export exactiv, checkiv

const _IVQ = Rational{BigInt}

function _iv_matrix(a, n, name)
    a isa Union{AbstractVector,AbstractMatrix} ||
        throw(ArgumentError("$name must be a vector or matrix"))
    Base.require_one_based_indexing(a)
    size(a,1) == n || throw(DimensionMismatch("$name must have $n rows"))
    out = Matrix{_IVQ}(undef, n, size(a,2))
    for j in axes(out,2), i in axes(out,1)
        x = a[i,j]
        x isa Union{Integer,Rational} && isfinite(x) ||
            throw(ArgumentError("$name[$i,$j] requires a finite integer or rational"))
        out[i,j] = x
    end
    out
end

function _iv_design(y,d,z; controls=nothing, intercept=true, cluster=nothing, correction=:cr1)
    y isa AbstractVector || throw(ArgumentError("y must be a vector"))
    n = length(y)
    n > 0 || throw(ArgumentError("empty sample"))
    intercept isa Bool || throw(ArgumentError("intercept must be true or false"))
    correction === :cr1 || correction === :cr0 ||
        throw(ArgumentError("correction must be :cr0 or :cr1"))
    Y, D, A = vec(_iv_matrix(y,n,"y")), _iv_matrix(d,n,"d"), _iv_matrix(z,n,"z")
    W = controls === nothing ? zeros(_IVQ,n,0) : _iv_matrix(controls,n,"controls")
    intercept && (W = hcat(ones(_IVQ,n),W))
    m, l = size(D,2), size(A,2)
    m > 0 || throw(ArgumentError("need at least one endogenous regressor"))
    l >= m || throw(ArgumentError("fewer excluded instruments than endogenous regressors"))
    X, Z = hcat(D,W), hcat(A,W)
    k, p = size(X,2), size(Z,2)
    n > k || throw(ArgumentError("need n > number of structural parameters"))
    n >= p || throw(ArgumentError("more instrument columns than observations"))
    keys = cluster === nothing ? (1:n) : cluster
    keys isa AbstractVector || throw(ArgumentError("cluster must be a vector"))
    Base.require_one_based_indexing(keys)
    length(keys) == n || throw(DimensionMismatch("cluster must have $n rows"))
    ids, clusters = Vector{Int}(undef,n), BigInt[]
    order = Dict{BigInt,Int}()
    for i in 1:n
        key = keys[i]
        key isa Integer || throw(ArgumentError("cluster[$i] must be an integer"))
        ids[i] = get!(order,BigInt(key)) do
            push!(clusters,key)
            length(clusters)
        end
    end
    G = length(clusters)
    G > 1 || throw(ArgumentError("need at least two clusters"))
    factor = correction === :cr1 ? (big(G)*(n-1))//(big(G-1)*(n-k)) : one(_IVQ)
    (; Y,D,W,X,Z,m,l,n,k,p,ids,clusters,G,correction,factor)
end

function _iv_inverse(gram, name)
    try
        inv(gram)
    catch err
        err isa SingularException || err isa ZeroPivotException || rethrow()
        throw(ArgumentError("$name is rank deficient"))
    end
end

function _iv_diagnostics(a,H)
    # Restricted RSS uses W only. Without W, it is the uncentered sum of squares.
    D, W = a.D, a.W
    restricted = isempty(W) ? D : D - W * ((W' * W) \ (W' * D))
    df1, df2 = a.l, a.n-a.p
    map(1:a.m) do j
        rss0 = sum(abs2,view(restricted,:,j))
        rss1 = sum(abs2,view(D,:,j) - view(H,:,j))
        0 <= rss1 < rss0 || throw(ArgumentError("no independent first-stage variation for d[$j]"))
        partial_r2 = (rss0-rss1)/rss0
        status = iszero(df2) ? :saturated : iszero(rss1) ? :perfect : :ok
        f = status === :ok ? (rss0-rss1)*df2/(rss1*df1) : missing
        (; partial_r2, f, df1, df2, status)
    end
end

function _iv_se(V)
    map(diag(V)) do v
        x = Float64(sqrt(BigFloat(v)))
        isfinite(x) && (x > 0 || iszero(v)) ||
            throw(ArgumentError("standard error outside display range; rescale the data"))
        x
    end
end

"""
    exactiv(y, d, z; controls=nothing, intercept=true, cluster=nothing, correction=:cr1)

Exact 2SLS on integer or rational columns. Vector or matrix d contains the
endogenous regressors and z the excluded instruments. Coefficients are ordered
as d, optional intercept, then controls. The first-stage matrix maps [z W] to
the fitted [d W], where W includes all exogenous columns. Each row is its own
cluster unless integer cluster labels are provided. Cluster order is by first
appearance. Use :cr0 for the unadjusted covariance. Only se is a Float64 display.
"""
function exactiv(y,d,z; kwargs...)
    a = _iv_design(y,d,z; kwargs...)
    instrument_inverse = _iv_inverse(a.Z' * a.Z, "instrument matrix [z W]")
    firststage = instrument_inverse * (a.Z' * a.X)
    fitted = a.Z * firststage
    gram = fitted' * a.X
    bread = _iv_inverse(gram, "projected regressors")
    coef = bread * (fitted' * a.Y)
    residuals = a.Y - a.X*coef
    scores = zeros(_IVQ,a.G,a.k)
    for j in 1:a.k, i in 1:a.n
        scores[a.ids[i],j] += fitted[i,j] * residuals[i]
    end
    influence = scores * bread
    uncorrected = influence' * influence
    vcov = a.factor .* uncorrected
    result = (; coef, residuals, firststage, fitted, instrument_inverse, gram, bread,
              scores, influence, uncorrected, vcov, se=_iv_se(vcov),
              diagnostics=_iv_diagnostics(a,fitted), nobs=a.n, nclusters=a.G, k=a.k,
              denominator=a.n-a.k, clusters=a.clusters, cluster_ids=a.ids,
              correction=a.correction, factor=a.factor)
    _iv_verify(result,a)
    result
end

_iv_require(ok, clause) = ok === true ? nothing : throw(ArgumentError("IV contract failed: $clause"))

# Check witnesses by identities, without solving for either stage's coefficients.
function _iv_verify(r,a)
    _iv_require(r isa NamedTuple, :record)
    for (field,dims) in ((:coef,(a.k,)), (:residuals,(a.n,)), (:firststage,(a.p,a.k)),
                         (:fitted,(a.n,a.k)), (:instrument_inverse,(a.p,a.p)),
                         (:gram,(a.k,a.k)), (:bread,(a.k,a.k)), (:scores,(a.G,a.k)),
                         (:influence,(a.G,a.k)), (:uncorrected,(a.k,a.k)), (:vcov,(a.k,a.k)))
        _iv_require(haskey(r,field), field)
        v = r[field]
        _iv_require(v isa Array{_IVQ} && size(v) == dims && all(isfinite,v),field)
    end
    metadata = (; nobs=a.n, nclusters=a.G, k=a.k, denominator=a.n-a.k,
                clusters=a.clusters, cluster_ids=a.ids, correction=a.correction, factor=a.factor)
    for (field,x) in pairs(metadata)
        _iv_require(haskey(r,field) && r[field] isa typeof(x) && isequal(r[field],x),field)
    end
    _iv_require((a.Z' * a.Z)*r.instrument_inverse == I, :instrument_rank)
    _iv_require(r.fitted == a.Z*r.firststage, :projection_span)
    _iv_require(all(iszero,a.Z'*(a.X-r.fitted)), :first_stage_moments)
    _iv_require(r.gram == r.fitted'*r.fitted && r.gram*r.bread == I, :projected_rank)
    _iv_require(r.residuals == a.Y - a.X*r.coef, :structural_residuals)
    _iv_require(all(iszero,r.fitted'*r.residuals), :structural_moments)
    # Verify cluster scores via the instrument moments, not the fitted rows.
    raw = zeros(_IVQ,a.G,a.p)
    for i in 1:a.n, j in 1:a.p
        raw[a.ids[i],j] += a.Z[i,j] * r.residuals[i]
    end
    _iv_require(raw * r.firststage == r.scores, :scores)
    _iv_require(r.influence * r.gram == r.scores, :influence)
    _iv_require(r.uncorrected == r.bread * (r.scores' * r.scores) * r.bread, :uncorrected)
    _iv_require(r.vcov == a.factor .* r.uncorrected, :vcov)
    _iv_require(haskey(r,:se) && r.se isa Vector{Float64} && isequal(r.se,_iv_se(r.vcov)), :se)
    diagnostics = _iv_diagnostics(a,r.fitted)
    _iv_require(haskey(r,:diagnostics) && r.diagnostics isa Vector &&
                length(r.diagnostics) == a.m &&
                all(i -> typeof(r.diagnostics[i]) === typeof(diagnostics[i]) &&
                         isequal(r.diagnostics[i],diagnostics[i]), 1:a.m), :diagnostics)
    true
end

"""
    checkiv(result, y, d, z; controls=nothing, intercept=true, cluster=nothing, correction=:cr1)

Check exact inverse, projection, structural moment, covariance and diagnostic
witnesses against the supplied data and design. Return true on success and
throw on mismatch. Does not establish instrument validity or identification
in the population. Supply original data, not a candidate's copy.
"""
checkiv(result,y,d,z; kwargs...) = _iv_verify(result,_iv_design(y,d,z; kwargs...))
