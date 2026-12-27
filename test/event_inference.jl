module EventInferenceTests
using Test
include("../src/VerifiedEvents.jl")
if !isdefined(VerifiedEvents,:eventinference)
    Base.include(VerifiedEvents,joinpath(@__DIR__,"..","src","EventInference.jl"))
end
using .VerifiedEvents

const data = let id=repeat(1:4;inner=3)
    (id,repeat(1:3;outer=4),[2,2,0,0][id],[0,2,5, 0,6,7, 0,0,5, 0,2,1])
end
const plan = EventContract(events=[0,-1,1,2],require_supported=false)
const trial = runevent(plan,data...)

@testset "Conditional DID sandwich and two-period contrast" begin
    q = eventinference(trial)
    @test q.events == [0,1]
    @test q.estimates == [3,3]
    @test q.clusters == [1,2,3,4] && q.nclusters == 4
    @test q.correction === :cr1 && q.factor == 4//3
    # Means by event: treated (4,6) vs comparison (1,3). Divide
    # deviations by two in each arm, with reversed sign for controls.
    @test q.scores == [-1 -1//2; 1 1//2; 1//2 -1; -1//2 1]
    @test q.vcov == [10//3 0; 0 10//3]
    @test q.se ≈ [sqrt(10/3),sqrt(10/3)]
    @test eltype(q.vcov) === eltype(q.scores) === Rational{BigInt}
    @test getproperty.(q.effects,:event) == [0,-1,1,2]
    @test getproperty.(q.effects,:status) == [:ok,:reference,:ok,:unsupported]
    @test all(i -> all(ismissing,(q.effects[i].se,q.effects[i].variance)),(2,4))
    @test q.effects[1].nclusters == 4 && q.effects[1].variance == 10//3
    d = eventcontrast(q,0,1)
    @test d.estimate == 0 && d.variance == 20//3
    @test d.scores == [1//2,-1//2,-3//2,3//2]
    @test d.se ≈ sqrt(20/3)
    u = eventinference(trial;correction=:cr0)
    @test u.factor == 1 && u.vcov == [5//2 0; 0 5//2]
    # Pair one treated unit with one control per cluster. The same estimates
    # now have positive covariance, which must enter the two-period contrast.
    cl = Dict(1=>-22,3=>-22,2=>91,4=>91)
    z = eventinference(trial;clusters=cl)
    @test z.clusters == [-22,91] && z.factor == 2
    @test z.scores == [-1//2 -3//2; 1//2 3//2]
    @test z.vcov == [1 3; 3 9] && z.se == [1,3]
    @test eventcontrast(z,0,1).variance == 4
    @test eventcontrast(z,1,0).scores == -eventcontrast(z,0,1).scores
    @test isequal(eventinference(runevent(plan,reverse.(data)...);clusters=cl),z)
    id,t,g,y = data
    @test isequal(eventinference(runevent(plan,id,t,g,y .+ 3id .- 4t)),q)
    @test isequal(eventinference(eventdid(id,t,g,10y;events=trial.events,scale=10)),q)
    @test eventinference(eventdid(id,t,g,zero(y);events=[0,1])).se == [0,0]
end

@testset "Changing comparison groups and cluster support" begin
    id = repeat(1:6;inner=3)
    t = repeat(1:3;outer=6)
    g = [2,2,3,3,0,0][id]
    y = [0,2,5, 0,6,7, 0,3,11, 0,1,13, 0,2,7, 0,6,7]
    fit(;kwargs...) = eventdid(id,t,g,y;events=[0,1],kwargs...)
    q = eventinference(fit();correction=:cr0)
    # At zero, the late group is a control in the early cell and treated
    # in the late cell. Its two contributions must be pooled before squaring.
    @test q.estimates == [4,-1]
    @test q.scores == [-1//2 -1//2; 1//2 1//2; -1//2 0; 3//4 0; -3//8 0; 1//8 0]
    @test q.vcov == [47//32 1//2; 1//2 1//2]
    @test getproperty.(q.effects,:nclusters) == [6,4]
    @test eventcontrast(q,0,1).estimate == -5
    @test eventcontrast(q,0,1).variance == 31//32
    common = eventinference(fit(composition=:common))
    @test common.factor == 6//5
    @test common.estimates == [1,-1]
    @test common.scores[:,1] == [-1,1,0,1//2,1//4,-3//4]
    never = eventinference(fit(composition=:common,controls=:never))
    @test never.clusters == [1,2,5,6] && never.factor == 4//3
    @test never.estimates == [0,-1]
    @test never.scores == [-1 -1//2; 1 1//2; 1 0; -1 0]
    @test eventcontrast(never,1,0).estimate == 1
    # Unit 1 is the only treated participant in cohort 2. The score from
    # that arm is identically zero, with the single-cluster arm flagged.
    one = eventinference(eventdid(id,t,[2,1,3,3,0,0][id],y;events=[0]))
    @test first(one.diagnostics).treated_clusters == 1 && one.scores[1,1] == 0
    @test one.clusters == [1,3,4,5,6]
    # Two active clusters overall cannot rescue a horizon with just one.
    @test_throws ArgumentError eventinference(fit();clusters=Dict(i=>(i in (3,4) ? 1 : 2) for i in 1:6))
end

@testset "Wide ticks and rejection checks" begin
    hi,lo = typemax(Int64),typemin(Int64)
    delta = big(hi)-lo
    wide = eventdid(repeat(1:4;inner=2),repeat(1:2;outer=4),
                    [2,2,2,2,0,0,0,0],[lo,hi,hi,lo,0,0,0,0];events=[0],scale=hi)
    @test only(eventinference(wide;correction=:cr0).vcov) == delta^2 // (2*big(hi)^2)
    @test_throws ArgumentError eventinference(trial;correction=:unknown)
    @test_throws ArgumentError eventinference(trial;clusters=[1,2,3,4])
    @test_throws ArgumentError eventinference(trial;clusters=Dict(1=>1,2=>2,3=>3))
    @test_throws ArgumentError eventinference(trial;clusters=Dict(i=>i for i in 1:5))
    @test_throws ArgumentError eventinference(trial;clusters=Dict(i=>true for i in 1:4))
    @test_throws ArgumentError eventinference(trial;clusters=Dict(i=>0 for i in 1:4))
    @test_throws ArgumentError eventinference(eventdid(data...;events=[-1,20]))
    @test_throws ArgumentError eventinference(eventdid(data...;events=[-1,0,20],composition=:common))
    for bad in (-1,2,0,false,99)
        @test_throws ArgumentError eventcontrast(eventinference(trial),0,bad)
    end
    bad = deepcopy(trial)
    bad.cells[1] = merge(bad.cells[1],(a=big(99),))
    @test_throws EventViolation eventinference(bad)
    inconsistent = eventinference(trial)
    inconsistent.vcov[1,2] += 1
    @test_throws EventViolation eventcontrast(inconsistent,0,1)
end
end
