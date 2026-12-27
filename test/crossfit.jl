module CrossFitTests
using Test
include("../src/CrossFit.jl")

const y = [2,4,0,6,2,5,4,8]
const d = [1,2,0,3,1,1,2,4]
const x = repeat([0,1],4)
const f = repeat([1,2];inner=4)
const g = repeat([11,12,21,22];inner=2)

@testset "PLR-DML2: eight-row hand calculation" begin
    r = dmlfit(y,d,x,f;cluster=g)
    @test checkdml(y,d,x,f,r;cluster=g)
    @test size(r.X) == (8,1)
    @test r.models[1].train == r.models[2].test == collect(5:8)
    @test r.models[1].test == r.models[2].train == collect(1:4)
    # For a binary predictor, OLS predictions are training group means.
    @test r.models[1].by == [3,7//2]
    @test r.models[1].bd == [3//2,1]
    @test r.models[2].by == [1,4]
    @test r.models[2].bd == [1//2,2]
    @test r.yhat == [3,13//2,3,13//2,1,5,1,5]
    @test r.dhat == [3//2,5//2,3//2,5//2,1//2,5//2,1//2,5//2]
    @test r.uy == [-1,-5//2,-3,-1//2,1,0,3,3]
    @test r.ud == [-1//2,-1//2,-3//2,1//2,1//2,-3//2,3//2,3//2]
    @test (r.numerator,r.denominator,r.beta) == (31//2,10,31//20)
    @test r.scores == [9,69,81,-51,9,-279,81,81] .// 80
    @test r.clusters == [11,12,21,22]
    @test r.cluster_scores == [39//40,3//8,-27//8,81//40]
    @test r.influence == [39//400,3//80,-27//80,81//400]
    @test iszero(sum(r.scores)) && iszero(sum(r.influence))
    @test r.factor == 4//3
    @test r.variance == 2211//10000
    @test r.se ≈ sqrt(0.2211)
    s = dmlfit(y,d,x,f;cluster=g,correction=:cr0)
    @test s.factor == 1 && s.variance == 6633//40000
    @test checkdml(y,d,x,f,s;cluster=g,correction=:cr0)
    # Holdout changes must have no effect on that fold's models or predictions.
    y2,d2 = copy(y),copy(d)
    y2[1],d2[2] = 100,-7
    v = dmlfit(y2,d2,x,f;cluster=g)
    @test r.models[1] == v.models[1] && r.models[2] != v.models[2]
    @test r.yhat[1:4] == v.yhat[1:4] && r.dhat[1:4] == v.dhat[1:4]
end

@testset "PLR-DML2: ridge, general folds and scale" begin
    r = dmlfit(y,d,x,f;cluster=g,lambda=1)
    # Centered X has training sum of squares one. Lambda=1 halves each
    # slope and keeps both fitted means equal to training means.
    @test r.models[1].by == [31//8,7//4] && r.models[1].bd == [7//4,1//2]
    @test r.models[2].by == [2,2] && r.models[2].bd == [1,1]
    @test (r.numerator,r.denominator,r.beta) == (143//8,41//4,143//82)
    @test r.variance == 367206//2825761
    @test checkdml(y,d,x,f,r;cluster=g,lambda=1)
    s = dmlfit(y,d,x,f;cluster=g,lambda=1//2)
    @test s.beta == 148//89 && s.variance == 21844797//125484482
    # Two duplicate columns with a unit penalty equal one with half a penalty.
    t = dmlfit(y,d,hcat(x,x),f;cluster=g,lambda=1)
    @test t.yhat == s.yhat && t.dhat == s.dhat && t.beta == s.beta
    @test t.models[1].by[2] == t.models[1].by[3]
    constonly = dmlfit(y,d,zeros(Int,8,0),f;cluster=g)
    @test constonly.yhat == repeat([19//4,3];inner=4)
    @test constonly.dhat == repeat([2,3//2];inner=4)
    @test constonly.yhat == dmlfit(y,d,ones(Int,8),f;cluster=g,lambda=1).yhat
    exact = dmlfit(2d .+ 3,d,x,f;cluster=g)
    @test exact.beta == 2 && exact.variance == 0 && exact.se == 0.0
    # Unequal fold sizes and non-monotone signed cluster IDs.
    f3 = [1,1,2,2,3,3,3,3]
    g3 = [0,0,-2,-2,8,8,1,1]
    a = dmlfit(y,d,x,f3;cluster=g3)
    @test a.clusters == [-2,0,1,8] && length(a.models) == 3
    @test a.models[1].train == collect(3:8) && a.models[3].train == collect(1:4)
    p = [4,8,7,1,5,2,3,6]
    b = dmlfit(y[p],d[p],x[p],f3[p];cluster=g3[p])
    @test (b.beta,b.variance,b.cluster_scores) == (a.beta,a.variance,a.cluster_scores)
    @test b.yhat == a.yhat[p] && b.dhat == a.dhat[p]
    unit = dmlfit(y,d,x,f)
    @test unit.clusters == collect(1:8) && unit.scores == unit.cluster_scores
    @test unit.factor == 8//7 && checkdml(y,d,x,f,unit)
    @test unit.variance != a.variance
    scaled = dmlfit(y .// 10,d,x,f)
    @test scaled.beta == unit.beta/10 && scaled.variance == unit.variance/100
    huge = dmlfit(y .* big(10)^170,d,x,f)
    @test isfinite(huge.se) && huge.se ≈ unit.se * 1e170
    small = dmlfit(y .// big(10)^170,d,x,f)
    @test small.se > 0 && small.se ≈ unit.se * 1e-170
end

@testset "PLR-DML2: design rejection" begin
    @test_throws DimensionMismatch dmlfit(y,d[1:7],x,f)
    @test_throws DimensionMismatch dmlfit(y,d,x,f;cluster=g[1:7])
    @test_throws ArgumentError dmlfit(y,d,x,f;cluster=[11,11,12,12,11,11,22,22])
    @test_throws ArgumentError dmlfit(y,d,x,ones(Int,8))
    @test_throws ArgumentError dmlfit(y,d,x,f .+ 1)
    @test_throws ArgumentError dmlfit(y,d,x,2f)
    @test_throws ArgumentError dmlfit(y,d,x,Float64.(f))
    @test_throws ArgumentError dmlfit(y,d,x,f;cluster=fill(big(2)^100,8))
    @test_throws ArgumentError dmlfit(y,d,x,f;lambda=-1)
    @test_throws ArgumentError dmlfit(y,d,x,f;lambda=1//0)
    @test_throws ArgumentError dmlfit(y,d,x,f;lambda=0.0)
    @test_throws ArgumentError dmlfit(y,d,x,f;correction=:hc2)
    @test_throws ArgumentError dmlfit(y,d,x,f;correction=missing)
    @test_throws ArgumentError dmlfit(y,d,hcat(x,x),f)
    @test_throws ArgumentError dmlfit(y,d,[0,1,0,1,1,1,1,1],f)
    @test_throws ArgumentError dmlfit(y,x,x,f)
    @test_throws ArgumentError dmlfit(y,Float64.(d),x,f)
    @test_throws ArgumentError dmlfit(y,d,trues(8),f)
    @test_throws ArgumentError dmlfit([missing;y[2:end]],d,x,f)
    @test_throws ArgumentError dmlfit(Int[],Int[],Int[],Int[])
end

@testset "PLR-DML2: reject altered proof fields" begin
    r = dmlfit(y,d,x,f;cluster=g)
    check(v) = checkdml(y,d,x,f,v;cluster=g)
    @test_throws ArgumentError check(nothing)
    @test_throws ArgumentError check(merge(r,(beta=Float64(r.beta),)))
    @test_throws ArgumentError check(merge(r,(extra=1,)))
    @test_throws ArgumentError checkdml(y,d,x,f,r;cluster=g,lambda=1)
    @test_throws ArgumentError checkdml(y,d,x,f,r;cluster=g,correction=:cr0)
    @test_throws ArgumentError checkdml(y,d,x,f,r)
    @test_throws ArgumentError checkdml(y,d,x,3 .- f,r;cluster=g)
    @test_throws ArgumentError checkdml(y,d,1 .- x,f,r;cluster=g)
    @test_throws ArgumentError checkdml(y .+ 1,d,x,f,r;cluster=g)
    @test_throws ArgumentError checkdml(y,d .+ 1,x,f,r;cluster=g)
    for field in (:yhat,:dhat,:uy,:ud,:cluster_scores,:clusters,:scores,:influence,:X,:fold,:cluster)
        candidate = deepcopy(r)
        getproperty(candidate,field)[1] += 1
        @test_throws ArgumentError check(candidate)
    end
    for field in (:train,:test,:by,:bd)
        candidate = deepcopy(r)
        getproperty(candidate.models[1],field)[1] += 1
        @test_throws ArgumentError check(candidate)
    end
    for field in (:beta,:numerator,:denominator,:variance,:factor,:se)
        candidate = merge(r,NamedTuple{(field,)}((getproperty(r,field)+1,)))
        @test_throws ArgumentError check(candidate)
    end
    short = deepcopy(r)
    pop!(short.models)
    @test_throws ArgumentError check(short)
    @test_throws ArgumentError check(merge(r,(uy=r.uy[1:7],)))
    bad = deepcopy(r)
    bad.models[1].by[1] = big(1)//0
    @test_throws ArgumentError check(bad)
    # Preserve the pooled zero score while invalidating individual scores.
    bad = deepcopy(r)
    bad.scores[1] += 1
    bad.scores[2] -= 1
    @test_throws ArgumentError check(bad)
    @test check(r)
end
end
