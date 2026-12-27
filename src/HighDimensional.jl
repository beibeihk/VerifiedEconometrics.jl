# Included directly by VerifiedEconometrics. All helpers are private and prefixed.
using LinearAlgebra

struct _HDFactor
    id::Vector{Int}       # dense level numbers, in sample order
    count::Vector{Int}
end

function _hd_factor(v::AbstractVector, n::Int)
    Base.require_one_based_indexing(v)
    length(v) == n || throw(DimensionMismatch("FE and cluster lengths must match y"))
    labels = Dict{eltype(v),Int}()
    id, count = Vector{Int}(undef, n), Int[]
    for i in 1:n
        key = v[i]
        key isa Integer || throw(ArgumentError("each FE and cluster key must be an integer"))
        g = get!(labels, key, length(labels) + 1)
        g > length(count) && push!(count, 0)
        count[g] += 1
        id[i] = g
    end
    _HDFactor(id, count)
end

# The XOR of the surviving row indices identifies the unique remaining row
# as soon as a level becomes a singleton. No scans of partially deleted groups.
function _hd_peel!(factors, n)
    pending = Int[]
    xorids = [zeros(Int, length(f.count)) for f in factors]
    for (f, ids) in zip(factors, xorids)
        @inbounds for i in 1:n
            ids[f.id[i]] ⊻= i
        end
        for g in eachindex(ids)
            f.count[g] == 1 && push!(pending, ids[g])
        end
    end
    removed = falses(n)
    while !isempty(pending)
        i = pop!(pending)
        removed[i] && continue
        removed[i] = true
        for (f, ids) in zip(factors, xorids)
            g = f.id[i]
            ids[g] ⊻= i
            f.count[g] -= 1
            f.count[g] == 1 && push!(pending, ids[g])
        end
    end
    findall(!, removed)
end

function _hd_sample(f, rows)
    length(rows) == length(f.id) && return f
    mapid = zeros(Int, length(f.count))
    id, count = Vector{Int}(undef, length(rows)), Int[]
    for (j, i) in enumerate(rows)
        old = f.id[i]
        if mapid[old] == 0
            push!(count, 0)
            mapid[old] = length(count)
        end
        id[j] = mapid[old]
        count[id[j]] += 1
    end
    _HDFactor(id, count)
end

function _hd_design(fes, cluster, n)
    fe = _HDFactor[_hd_factor(v, n) for v in fes]
    cl = _hd_factor(cluster, n)
    rows = _hd_peel!(fe, n)
    isempty(rows) && throw(ArgumentError("no observations after recursive singleton removal"))
    [_hd_sample(f, rows) for f in fe], _hd_sample(cl, rows), rows
end

function _hd_nested(f, cluster)
    owner = zeros(Int, length(f.count))
    for i in eachindex(f.id)
        a, g = f.id[i], cluster.id[i]
        owner[a] == 0 || owner[a] == g || return false
        owner[a] = g
    end
    true
end

@inline function _hd_root!(parent, i)
    while parent[i] > 0
        p = parent[i]
        parent[p] > 0 && (parent[i] = parent[p])
        i = p
    end
    i
end

# Number of components in the bipartite incidence graph of two effects.
function _hd_components(a, b)
    offset = length(a.count)
    ncomp = offset + length(b.count)
    parent = fill(-1, ncomp)
    for i in eachindex(a.id)
        u = _hd_root!(parent, a.id[i])
        v = _hd_root!(parent, b.id[i] + offset)
        u == v && continue
        if parent[u] > parent[v]
            u, v = v, u
        end
        parent[u] += parent[v]
        parent[v] = u
        ncomp -= 1
        ncomp == 1 && break
    end
    ncomp
end

# reghdfe, default dof(all), intercept-only FE. Keep the supplied FE order.
function _hd_dof(fe, cl)
    nested = [_hd_nested(f, cl) for f in fe]
    nested_adj = Int(any(nested))
    nonnested = findall(!, nested)
    contributions = zeros(Int, length(fe))
    for (j, b) in enumerate(nonnested)
        redundant = nested_adj
        for i in 1:(j-1)
            redundant = max(redundant, _hd_components(fe[nonnested[i]], fe[b]))
        end
        contributions[b] = length(fe[b].count) - redundant
    end
    df_a = sum(contributions)
    dof_method = length(nonnested) <= 2 ? :exact_nonnested : :pairwise
    (; df_a, contributions, nested, nested_adj, dof_method)
end

@inline function _hd_value(x)
    x isa Real && isfinite(x) || throw(ArgumentError("y and X must be finite and nonmissing"))
    z = Float64(x)
    isfinite(z) && (iszero(x) || !iszero(z)) || throw(ArgumentError("outside Float64 range"))
    x isa Integer && z != x && throw(ArgumentError("integer not exactly representable in Float64"))
    z
end

# Remove a common offset before scaling. The FE span always contains 1.
function _hd_column!(z, v, rows, outcome)
    for i in eachindex(rows)
        z[i] = _hd_value(v[rows[i]])
    end
    origin = z[1]
    z .-= origin
    z .-= sum(z) / length(z)
    scale = norm(z)
    isfinite(scale) || throw(ArgumentError("centered column outside Float64 range"))
    if iszero(scale)
        outcome && return 1.0
        throw(ArgumentError("constant regressor absorbed by fixed effects"))
    end
    z ./= scale
    scale
end

# Kahan group sums. With apply=false, report ||P_f z||₂ without changing z.
function _hd_projection!(z, f, sums, correction, apply)
    @inbounds for g in eachindex(f.count)
        sums[g] = correction[g] = 0.0
    end
    @inbounds for i in eachindex(z)
        g = f.id[i]
        delta = z[i] - correction[g]
        t = sums[g] + delta
        correction[g] = (t - sums[g]) - delta
        sums[g] = t
    end
    if apply
        @inbounds for g in eachindex(f.count)
            sums[g] /= f.count[g]
        end
        @inbounds for i in eachindex(z)
            z[i] -= sums[f.id[i]]
        end
        return 0.0
    end
    ss = 0.0
    @inbounds for g in eachindex(f.count)
        ss += abs2(sums[g]) / f.count[g]
    end
    sqrt(ss)
end

function _hd_absorb!(A, fe, tol, maxiter)
    sums = zeros(maximum(f -> length(f.count), fe))
    correction = similar(sums)
    max_orthogonality, iterations = 0.0, 0
    # Columns have independent stopping times. A zero outcome is allowed.
    for (j, z) in enumerate(eachcol(A))
        converged = false
        for it in 1:maxiter
            for f in fe
                _hd_projection!(z, f, sums, correction, true)
            end
            znorm = norm(z)
            if j < size(A, 2) && znorm <= sqrt(eps(Float64))
                throw(ArgumentError("regressor $j absorbed or nearly absorbed by FE"))
            end
            violation = 0.0
            for f in fe
                r = _hd_projection!(z, f, sums, correction, false)
                violation = max(violation, r / max(znorm, sqrt(eps(Float64))))
                violation > tol && break
            end
            if violation <= tol
                iterations = max(iterations, it)
                max_orthogonality = max(max_orthogonality, violation)
                converged = true
                break
            end
        end
        converged || throw(ArgumentError("FE projection failed to converge for column $j after $maxiter sweeps"))
    end
    (; iterations, max_orthogonality)
end

# Aggregate U_i * normalized residual_i by cluster. This avoids X'X inversion.
function _hd_scores(U, e, cl)
    scores = zeros(length(cl.count), size(U, 2))
    correction = zeros(length(cl.count))
    for j in axes(U, 2)
        fill!(correction, 0.0)
        @inbounds for i in axes(U, 1)
            g = cl.id[i]
            delta = U[i, j] * e[i] - correction[g]
            t = scores[g, j] + delta
            correction[g] = (t - scores[g, j]) - delta
            scores[g, j] = t
        end
    end
    scores
end

"""
    highdimfit(y, X; fes, cluster, tol=1e-12, maxiter=10000)

Unweighted Float64 least squares with an ordered tuple of integer categorical
effects, no explicit constant in X, and one integer cluster label per row.
Drops recursive FE singletons, rejects invalid data and unstable regressors.
CR1 applies the reghdfe default pairwise/nested adjustment. With three or
more nonnested effects the degrees-of-freedom count can be conservative.
The returned rows index the original sample in residual order.
"""
function highdimfit(y::AbstractVector, X::AbstractMatrix; fes, cluster, tol=1e-12, maxiter=10000)
    Base.require_one_based_indexing(y, X)
    n, k = size(X)
    length(y) == n || throw(DimensionMismatch("y and X lengths differ"))
    n > 0 && k > 0 || throw(ArgumentError("empty regression"))
    fes isa Tuple && !isempty(fes) && all(v -> v isa AbstractVector, fes) ||
        throw(ArgumentError("fes must be a nonempty tuple of integer vectors"))
    cluster isa AbstractVector || throw(ArgumentError("cluster must be an integer vector"))
    tol isa Real && isfinite(tol) && 0 < Float64(tol) < 1 ||
        throw(ArgumentError("tol must be between 0 and 1"))
    maxiter isa Integer && 1 <= maxiter <= typemax(Int) ||
        throw(ArgumentError("maxiter must be a positive integer"))
    tol = Float64(tol)
    fe, cl, rows = _hd_design(fes, cluster, n)
    nobs, nclusters = length(rows), length(cl.count)
    nclusters > 1 || throw(ArgumentError("cluster CR1 requires at least two retained clusters"))
    if nobs < n
        # Explicitly reject invalid values even in peeled observations.
        foreach(_hd_value, y)
        foreach(_hd_value, X)
    end
    dof = _hd_dof(fe, cl)
    denominator = nobs - k - dof.df_a - dof.nested_adj
    denominator > 0 || throw(ArgumentError("nonpositive CR1 denominator"))
    cr1 = (nclusters / (nclusters-1)) * ((nobs-1) / denominator)

    A = Matrix{Float64}(undef, nobs, k+1)
    scales = [_hd_column!(view(A, :, j), view(X, :, j), rows, false) for j in 1:k]
    v = view(A, :, k+1)
    sy = _hd_column!(v, y, rows, true)
    convergence = _hd_absorb!(A, fe, tol, Int(maxiter))

    # Thin SVD on centered, unit-scaled inputs after absorption. Absolute
    # and relative tests catch both near-FE and mutual collinearity.
    decomp = svd!(view(A, :, 1:k); full=false)
    U, sigma, Vt = decomp.U, decomp.S, decomp.Vt
    rcond = last(sigma) / max(1.0, first(sigma))
    cutoff = max(sqrt(eps(Float64)), 10tol)
    rcond > cutoff || throw(ArgumentError("collinear or ill-conditioned regressors after FE absorption"))
    projection = transpose(U) * v
    e = v - U * projection
    normal_error = norm(transpose(U) * e)
    normal_error <= max(tol, 100eps(Float64)*k) ||
        throw(ArgumentError("least-squares first-order conditions failed"))
    # B maps coefficients from the U basis to the original X and y units.
    B = Diagonal(sy ./ scales) * transpose(Vt) * Diagonal(inv.(sigma))
    coef = B * projection
    residuals = sy .* e
    influence = _hd_scores(U, e, cl) * transpose(B)
    vcov = cr1 .* (transpose(influence) * influence)
    all(isfinite, coef) && all(isfinite, vcov) && all(isfinite, residuals) ||
        throw(ArgumentError("coefficient, residual or covariance outside Float64 range"))
    se = sqrt.(diag(vcov))
    (; coef, vcov, se, residuals, rows, nobs, nclusters, k, dof...,
       denominator, cr1, convergence..., normal_error, rcond)
end
