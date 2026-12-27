module EventDesignUnit
using Test
include(joinpath(@__DIR__, "..", "src", "EventDesign.jl"))

# Seven units, dates 2:6. The first and last onsets are outside the panel.
# Only the group starting in 3 has two treated units.
const ids = Int64[typemin(Int64), typemax(Int64), -31, 47, -3, 0, 77]
const onsets = [1, 2, 3, 3, 5, 0, 9]
const paths = [
    [101, -50, 10, 0, 0],
    [0, 100, 100, 200, 300],
    [20, 32, 45, 64, 95],
    [10, 16, 23, 34, 50],
    [0, 6, 10, 18, 30],
    [10, 12, 15, 19, 24],
    [-20, -16, -12, -8, -4]
]
const id = reverse(repeat(ids; inner=5))
const dates = reverse(repeat(2:6; outer=7))
const cohort = reverse(repeat(onsets; inner=5))
const y = reverse(vcat(paths...))

cell(m, g, e) = only(c for c in m.cells if c.g == g && c.event == e)
effect(m, e) = only(r for r in m.effects if r.event == e)
fit(; events=[1,-1,0,2,-2,-3], kw...) = eventdid(id,dates,cohort,y;events,scale=10,kw...)

@testset "eventdid: exact cohort contrasts and explicit support" begin
    m = fit()
    @test m.events == [1,-1,0,2,-2,-3]
    @test m.controls == :notyet && m.composition == :available && m.scale == 10
    @test length(m.panel) == 35 && issorted([(r.id,r.time) for r in m.panel])
    @test first(m.panel) == (id=typemin(Int64),time=2,cohort=1,y=101)
    @test [(c.g,c.event) for c in m.cells] == [(g,e) for e in m.events for g in (2,3,5)]
    @test [r.event for r in m.effects] == m.events
    @test all(c -> c.used == (c.status === :ok), m.cells)
    @test all(c -> ismissing(c.a) && ismissing(c.b) && ismissing(c.estimate),
              filter(c -> c.status !== :ok, m.cells))
    @test cell(m,2,-3).status === :no_base
    @test cell(m,2,-1).status === :reference
    @test cell(m,5,2).status === :outside && cell(m,5,2).nc == 2
    @test cell(m,3,-2).status === :outside && cell(m,3,-2).nc == 3
    @test effect(m,-1).status === :reference && ismissing(effect(m,-1).estimate)
    @test isempty(effect(m,-1).cohorts) && effect(m,-1).weight == 0

    d = cell(m,3,0)
    @test (d.nt,d.nc,d.a,d.b) == (2,3,18,12)
    @test d.a isa BigInt && d.b isa BigInt && d.estimate isa Rational{BigInt}
    @test d.estimate == 1//2 && cell(m,5,0).estimate == 2//5
    @test effect(m,0).cohorts == [3,5] && effect(m,0).weight == 3
    @test effect(m,0).estimate == 7//15
    @test effect(m,0).estimate isa Rational{BigInt}
    @test cell(m,3,1).estimate == 17//15 && cell(m,5,1).estimate == 23//20
    @test effect(m,1).estimate == 41//36
    # Cohort 5 ceases to be eligible exactly at t=5.
    @test cell(m,3,2).nc == 2 && effect(m,2).estimate == 47//20
    # Cohort 3 was untreated at t=2, but is already treated at g-1=4.
    @test cell(m,5,-3).nc == 2 && effect(m,-3).estimate == -7//20
    @test effect(m,-2).estimate == -1//20
    never = fit(controls=:never)
    @test cell(never,3,0).nc == 1 && cell(never,3,0).estimate == 7//10
    @test effect(never,0).estimate == 3//5

    keep = (cohort .!= 0) .& (cohort .!= 9)
    absent = eventdid(id[keep],dates[keep],cohort[keep],y[keep];events=[0,2],scale=10)
    @test cell(absent,5,0).status === :no_controls && cell(absent,5,0).nc == 0
    @test effect(absent,0).estimate == 3//10
    @test effect(absent,2).status === :unsupported && ismissing(effect(absent,2).estimate)
    @test effect(absent,2).weight == 0 && isempty(effect(absent,2).cohorts)
end

@testset "common support and empty estimands" begin
    m = fit(events=[1,-1,0,2], composition=:common)
    @test effect(m,-1).status === :reference
    @test all(e -> effect(m,e).cohorts == [3] && effect(m,e).weight == 2, [1,0,2])
    @test [effect(m,e).estimate for e in [1,0,2]] == [17//15,1//2,47//20]
    @test cell(m,5,0).status === :ok && !cell(m,5,0).used && cell(m,5,0).estimate == 2//5
    @test cell(m,3,0).used && !cell(m,3,-1).used
    none = fit(composition=:common)
    @test all(c -> !c.used, none.cells)
    @test all(e -> ismissing(e.estimate) && e.weight == 0 && isempty(e.cohorts), none.effects)
    @test all(e -> e.status === (e.event == -1 ? :reference : :unsupported), none.effects)
    onlyref = fit(events=[-1], composition=:common)
    @test all(c -> c.status === :reference && !c.used, onlyref.cells)
    @test ismissing(only(onlyref.effects).estimate)
    outside = eventdid(id,dates,ifelse.(cohort .== 0, 0, 9),y;events=[-1,0])
    @test isempty(outside.cells) && length(outside.effects) == 2
    @test effect(outside,0).status === :unsupported && effect(outside,-1).status === :reference
end

@testset "exact arithmetic beyond machine differences and dates" begin
    hi, lo = typemax(Int64), typemin(Int64)
    m = eventdid(repeat(1:4;inner=2), repeat([hi-1,hi];outer=4),
                 [hi,hi,hi,hi,0,0,0,0], [lo,hi,lo,hi,hi,lo,hi,lo];
                 events=[0,hi,lo], scale=hi)
    delta = big(hi) - lo
    @test cell(m,hi,0).a == 2*delta && cell(m,hi,0).b == -2*delta
    @test effect(m,0).estimate == 2*delta // hi
    @test cell(m,hi,hi).t == 2*big(hi) && cell(m,hi,hi).status === :outside
    @test cell(m,hi,lo).t == -1 && cell(m,hi,lo).status === :outside
end

@testset "reject malformed event panels" begin
    @test_throws ArgumentError fit(events=Int[])
    @test_throws ArgumentError fit(events=[0,-1,0])
    @test_throws ArgumentError fit(events=[false])
    @test_throws ArgumentError fit(events=[big(typemax(Int64))+1])
    @test_throws ArgumentError fit(controls=:always)
    @test_throws ArgumentError fit(composition=:balanced)
    @test_throws ArgumentError eventdid(id,dates,cohort,y;events=[0],scale=0)
    @test_throws ArgumentError eventdid(id,dates,cohort,y;events=[0],scale=true)
    @test_throws ArgumentError eventdid(id,dates,cohort,Float64.(y);events=[0])
    @test_throws ArgumentError eventdid(id,dates,cohort,fill(big(2)^63,35);events=[0])
    @test_throws DimensionMismatch eventdid(id[2:end],dates,cohort,y;events=[0])
    @test_throws ArgumentError eventdid(Int[],Int[],Int[],Int[];events=[0])
    @test_throws ArgumentError eventdid(id,dates,fill(-1,35),y;events=[0])
    @test_throws ArgumentError eventdid(id,dates .- 2,cohort,y;events=[0])
    @test_throws ArgumentError eventdid(id,dates,vcat(1,cohort[2:end]),y;events=[0])
    @test_throws ArgumentError eventdid(id,vcat(dates[2],dates[2:end]),cohort,y;events=[0])
    @test_throws ArgumentError eventdid(id[2:end],dates[2:end],cohort[2:end],y[2:end];events=[0])
    @test_throws ArgumentError eventdid(id,ifelse.(dates .== 6, typemax(Int64),dates),cohort,y;events=[0])
end

end
