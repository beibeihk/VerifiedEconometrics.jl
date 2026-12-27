module HighDimensionalUnit

using Test, LinearAlgebra, Random
include(joinpath(@__DIR__, "..", "src", "HighDimensional.jl"))

# Deliberately slow, independent row filters and explicit-dummy OLS for small n.
# Neither helper uses the production recoding, graph, or within transformations.
function dummy_rows(fes, n)
    rows = collect(1:n)
    while true
        kept = [i for i in rows if all(v -> count(==(v[i]), v[rows]) >= 2, fes)]
        length(kept) == length(rows) && return rows
        rows = kept
    end
end

function dummy_reference(y, X, fes, cluster)
    rows = dummy_rows(fes, length(y))
    y, X = y[rows], X[rows, :]
    cl, fe = cluster[rows], [f[rows] for f in fes]
    n, k = size(X)
    ds = [Float64.(v .== transpose(unique(v))) for v in fe]
    D = hcat(ds...)
    # Select independent nuisance columns only. Use the left inverse of the
    # full expanded design to compute each observation's slope influence.
    basis = qr(D, ColumnNorm()).p[1:rank(D)]
    Z = hcat(X, D[:, basis])
    @test rank(Z) == size(Z, 2)
    left = Z \ Matrix{Float64}(I, n, n)
    beta = left * y
    resid = y - Z * beta
    meat = zeros(k, k)
    G = length(unique(cl))
    for g in unique(cl)
        mask = cl .== g
        influence = left[1:k, mask] * resid[mask]
        meat .+= influence * transpose(influence)
    end
    nested = [all(a -> onecluster(cl[v .== a]), unique(v)) for v in fe]
    eligible = ds[.!nested]
    # Independent pairwise rank increments from dense matrices. Adding the
    # first nonnested FE pays for an intercept only in the nonnested case.
    df = 0
    for (j, M) in enumerate(eligible)
        df += j == 1 ? rank(M) - Int(any(nested)) :
            minimum(rank(hcat(N, M)) - rank(N) for N in eligible[1:j-1])
    end
    if !isempty(eligible) && length(eligible) <= 2
        @test df + Int(any(nested)) == rank(hcat(eligible...))
    end
    q = G * (n-1) / ((G-1) * (n-k-df-Int(any(nested))))
    (; rows, coef=beta[1:k], resid, vcov=q*meat, q, df, nested, G, rankD=rank(D))
end

onecluster(v) = length(unique(v)) == 1

function compare(y, X, fes, cluster)
    expected = dummy_reference(y, X, fes, cluster)
    model = highdimfit(y, X; fes, cluster)
    @test model.rows == expected.rows
    @test model.nobs == length(expected.rows) == length(model.residuals)
    @test model.nclusters == expected.G
    @test model.k == size(X, 2)
    @test model.df_a == expected.df
    @test model.nested == expected.nested
    @test model.nested_adj == Int(any(expected.nested))
    @test model.dof_method == (count(!, expected.nested) <= 2 ? :exact_nonnested : :pairwise)
    @test model.cr1 ≈ expected.q rtol=2e-15
    @test model.coef ≈ expected.coef rtol=5e-10 atol=5e-11
    @test model.residuals ≈ expected.resid rtol=5e-10 atol=5e-11
    @test model.vcov ≈ expected.vcov rtol=5e-10 atol=5e-11
    @test model.se ≈ sqrt.(diag(expected.vcov)) rtol=5e-10 atol=5e-11
    @test issymmetric(model.vcov)
    @test model.max_orthogonality <= 1e-12
    @test model.normal_error <= 1e-12
    @test norm(X[model.rows, :]' * model.residuals) < 1e-8
    for v in fes
        groups = v[model.rows]
        @test maximum(g -> abs(sum(model.residuals[groups .== g])), unique(groups)) < 1e-8
    end
    model
end

@testset "highdimfit: dummy OLS and CR1" begin
    rng = MersenneTwister(314159)
    i = repeat(1:8, inner=6)
    t = repeat(1:6, outer=8)
    n = length(i)
    g = cld.(i, 2)
    X = randn(rng, n, 3)
    y = 0.6i + 0.4t + X * [1.25, -0.3, 0.7] + randn(rng, n)
    m = compare(y, X, (i,), i)
    @test m.df_a == 0 && m.denominator == n - 3 - 1
    m = compare(y, X, (i,), t)
    @test m.df_a == 8 && m.denominator == n - 3 - 8
    m = compare(y, X, (t, i), g)
    @test m.contributions == [5, 0] && m.nested_adj == 1
    m = compare(y, X, (i, g), g)
    @test m.contributions == [0, 0] && m.nested_adj == 1
    m = compare(y, X, (i, t), 1:n)
    @test m.df_a == 13 && m.nested_adj == 0
    # IDs need only be integer keys, not compact, signed, or machine-sized.
    m2 = compare(y, X, (Int128(2)^83 .+ i, -101t), 1:n)
    @test m2.coef == m.coef
    compare(y, X, (i, t, i, g), 1:n)
    compare(y, X, (i, t, g), i)
    # A disconnected graph, with a duplicate cell for each retained pair.
    ix = repeat(i, inner=2)
    tx = repeat(t .+ 20 .* (i .> 4), inner=2)
    m = compare(repeat(y, inner=2), repeat(X, inner=(2, 1)), (ix, tx), 1:(2n))
    @test m.df_a == 8 + 12 - 2
    @test m.contributions == [8, 10]

    # Unbalanced panels with accidental singletons and repeated cells.
    for rep in 1:14
        a, b = rand(rng, 1:9, 72), rand(rng, 1:8, 72)
        c = rand(rng, 1:5, 72)
        fe = rep % 3 == 0 ? (a, b, c) : (a, b)
        cl = iseven(rep) ? a : rand(rng, 1:9, 72)
        design = randn(rng, 72, mod1(rep, 4))
        dep = 0.75a + 0.3b - 0.2c + design[:, 1] + randn(rng, 72)
        compare(dep, design, fe, cl)
    end

    # Three nonnested FE with an extra linear dependency k=i+j. Pairwise
    # components do not see this dependency. Test the documented convention.
    cells = [(a,b,c) for a in 1:3 for b in 1:3 for c in 1:4]
    a, b, cl = first.(cells), getindex.(cells, 2), last.(cells)
    fe = (a, b, a+b)
    z, x = randn(rng, 36), randn(rng, 36, 2)
    m = compare(z, x, fe, cl)
    @test m.dof_method == :pairwise && m.df_a == 9
    @test dummy_reference(z, x, fe, cl).rankD == 8
end

@testset "singleton cascade, numerical safeguards, and unit changes" begin
    rng = MersenneTwister(8675309)
    a = repeat(1:8, inner=5)
    b = repeat(1:5, outer=8)
    n = length(a)
    X, y = randn(rng, n, 2), randn(rng, n)
    # A dangling path. Group 1 of the first effect is nested in cluster
    # after peeling, even though the deleted attachment had another cluster.
    u = vcat(a, [1, 9, 9, 10, 10, 11, 11, 12])
    v = vcat(b, [6, 6, 7,  7,  8,  8,  9,  9])
    cl = vcat(a, fill(27, 8))
    ix = randperm(rng, n+8)
    yy = vcat(y, randn(rng, 8))[ix]
    xx = vcat(X, randn(rng, 8, 2))[ix, :]
    m = compare(yy, xx, (u[ix], v[ix]), cl[ix])
    @test m.rows == findall(<=(n), ix) && m.nclusters == 8 && m.nested == [true, false]
    # Keep the long stress case opt-in, preserving the same cascading path.
    depth = get(ENV,"VE_STRESS","0") == "1" ? 10000 : 12
    long_a = vcat(a, 1, repeat(9:(8+depth), inner=2)[1:end-1])
    long_b = vcat(b, repeat(6:(5+depth), inner=2))
    long_y = vcat(y, zeros(2depth))
    long_X = vcat(X, zeros(2depth, 2))
    m = highdimfit(long_y, long_X; fes=(long_a, long_b), cluster=long_a)
    @test m.rows == 1:n
    ref = highdimfit(y, X; fes=(a,b), cluster=a)
    @test m.coef == ref.coef && m.se == ref.se

    # Centered per-column scaling should not penalize mixed units.
    units = [1e10, 1e-8]
    m = highdimfit(-3y, X .* units'; fes=(a,b), cluster=a)
    @test m.coef .* units ≈ -3ref.coef rtol=1e-11
    @test m.se .* units ≈ 3ref.se rtol=1e-11
    @test m.residuals ≈ -3ref.residuals rtol=1e-11
    z = highdimfit(fill(5, n), X; fes=(a,b), cluster=a)
    @test all(iszero, z.coef) && all(iszero, z.vcov) && all(iszero, z.residuals)
    deg = highdimfit(3a + 5b, X; fes=(a,b), cluster=a)
    @test norm(deg.coef) < 1e-12 && norm(deg.residuals) < 1e-12

    fit(x; kw...) = highdimfit(y, x; fes=(a,b), cluster=a, kw...)
    @test_throws ArgumentError fit(hcat(X, ones(n)))
    @test_throws ArgumentError fit(hcat(X, a + 5b))
    @test_throws ArgumentError fit(hcat(X, X[:, 1] - X[:, 2]))
    @test_throws ArgumentError fit(hcat(X, X[:, 1] + 1e-12 * randn(rng,n)))
    @test_throws ArgumentError fit(hcat(X, a + 1e-11 * randn(rng,n)))
    @test_throws ArgumentError fit(X; tol=0.0)
    @test_throws ArgumentError fit(X; maxiter=-2)
    @test_throws ArgumentError fit(X; tol=NaN)
    @test_throws ArgumentError fit(hcat(X, fill(NaN,n)))
    @test_throws ArgumentError fit(hcat(X, fill(Inf,n)))
    @test_throws ArgumentError fit(reshape(fill(2^55+1,n),n,1))
    @test_throws ArgumentError fit(zeros(n,0))
    @test_throws DimensionMismatch fit(X[2:end, :])
    @test_throws DimensionMismatch highdimfit(y,X;fes=(a,b[2:end]),cluster=a)
    @test_throws DimensionMismatch highdimfit(y,X;fes=(a,),cluster=a[2:end])
    @test_throws ArgumentError highdimfit(y,X;fes=(),cluster=a)
    @test_throws ArgumentError highdimfit(y,X;fes=(1:n,),cluster=a)
    @test_throws ArgumentError highdimfit(y,X;fes=(a,),cluster=ones(Int,n))
    @test_throws ArgumentError highdimfit(y,X;fes=(Float64.(a),),cluster=a)
    @test_throws ArgumentError highdimfit(y,X;fes=(a,),cluster=Float64.(a))
    @test_throws ArgumentError highdimfit(vcat(missing,y[2:end]),X;fes=(a,),cluster=a)
    @test_throws ArgumentError highdimfit(y,X;fes=(a,),cluster=vcat(missing,a[2:end]))
    @test_throws ArgumentError highdimfit(vcat(y,NaN),vcat(X,ones(1,2));fes=(vcat(a,10),),cluster=vcat(a,8))
    @test_throws ArgumentError highdimfit(y[2:end],X[2:end,:];fes=(a[2:end],b[2:end]),cluster=a[2:end],maxiter=1)
    @test_throws ArgumentError highdimfit(y,ones(n,n-1);fes=(a,),cluster=a)
end

if get(ENV,"VE_STRESS","0") == "1"
@testset "synthetic 80k three-way FE smoke test" begin
    rng = MersenneTwister(20261227)
    n = 80000
    f = repeat(1:(n÷10), inner=10)
    t = rand(rng, 1:43, n)
    s = rand(rng, 1:140, n)
    g = cld.(f, 20)
    X = randn(rng, n, 4)
    beta = [1.25, -0.5, 0.8, 0.1]
    y = 0.01*f + 0.9*t + 0.2*s + X*beta + randn(rng, n)
    m = highdimfit(y, X; fes=(f,t,s), cluster=g)
    @test m.nobs == n && m.nclusters == 400
    @test m.nested == [true, false, false] && m.df_a == 181
    @test m.max_orthogonality <= 1e-12
    @test norm(m.coef - beta) < 0.05
    @test norm(transpose(X)*m.residuals) / n < 1e-11
    @test all(>(0), m.se)
end
end

end
