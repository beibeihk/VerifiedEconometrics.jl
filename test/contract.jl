module EventContractTests
using Test
include("../src/VerifiedEvents.jl")
using .VerifiedEvents
@testset "Requires, ensures, event weights, composition" begin
    i=repeat(1:5;inner=5)
    t=repeat(1:5;outer=5)
    g=[3,3,5,0,0][i]
    y=[100u+10s+(h>0 && s>=h ? (h==3 ? 20 : 80) : 0) for (u,s,h) in zip(i,t,g)]
    data=(i,t,g,y)
    work=get(ENV,"VE_EVENT_TEST_OUTPUT","")
    work=isempty(work) ? mktempdir() : work
    for mode in (:available,:common)
        indices=[-2,-1,0,1]
        c=EventContract(events=indices,controls=:notyet,composition=mode,scale=10)
        indices[1]=999
        key=eventid(c,data...)
        @test key==eventid(c,reverse.(data)...)
        r=runevent(c,data...)
        @test checkevent(c,data...,r)
        @test isequal(getproperty.(r.effects,:estimate),[0,missing,mode===:common ? 2 : 4,2])
        @test r.effects[3].cohorts==(mode===:common ? [3] : [3,5])
        @test_throws ArgumentError eventweights(r,-1)
        for e in (-2,0,1)
            w=eventweights(r,e)
            @test sum(z->z.weight,w)==0
            @test all(k->sum((z.weight for z in w if z.id==k);init=0)==0,1:5)
            @test all(k->sum((z.weight for z in w if z.time==k);init=0)==0,1:5)
        end
        shift=y.+(37 .*i).- (6 .*t)
        @test isequal(r.effects,runevent(c,i,t,g,shift).effects)
        @test key!=eventid(c,i,t,g,shift)
        @test_throws EventViolation checkevent(c,i,t,g,shift,r)
        dest=joinpath(work,string(mode))
        @test key==writeevent(dest,c,data...,r)
        @test_throws ArgumentError writeevent(dest,c,data...,r)
        println(mode," input ",key)
        badkernel=function(u,s,h,v;kwargs...)
            candidate=eventdid(u,s,h,v;kwargs...)
            candidate.effects[3]=merge(candidate.effects[3],(estimate=0//big(1),))
            candidate
        end
        @test_throws EventViolation runevent(c,data...;kernel=badkernel)
        r.cells[1]=merge(r.cells[1],(nc=123,))
        @test_throws EventViolation checkevent(c,data...,r)
    end
    @test_throws EventViolation runevent(EventContract(events=[1],min_controls=10),data...)
    @test_throws EventViolation runevent(EventContract(events=[9]),data...)
    @test only(runevent(EventContract(events=[9],require_supported=false),data...).effects).status==:unsupported
    @test_throws EventViolation runevent(EventContract(events=[0]),i,t,g[1:8],y)
    @test_throws ArgumentError EventContract(events=[0,0])
    @test_throws ArgumentError EventContract(events=[1],min_treated=0)
end
@testset "Turnover and fixed comparisons" begin
    i=repeat(1:5;inner=5)
    t=repeat(1:5;outer=5)
    g=[3,3,5,0,0][i]
    y=[h>0 && s>=h ? (h==3 ? 20 : 80) : 0 for (s,h) in zip(t,g)]
    c=EventContract(events=[0,1,-1,2],scale=10)
    r=runevent(c,i,t,g,y)
    d=eventchange(r,0,1)
    @test (d.total,d.within,d.control_mix,d.cohort_mix)==(-2,0,0,-2)
    @test d.cohorts==[3] && d.weight==2
    @test_throws ArgumentError eventchange(r,-1,0)
    @test_throws ArgumentError eventchange(r,1,1)
    @test_throws ArgumentError eventchange(r,1,17)
    # At +1 the late unit is an untreated comparator. By +2 it has exited.
    v=copy(y); v[(i.==3).&(t.==4)].+=30
    s=runevent(c,i,t,g,v)
    z=eventchange(s,1,2)
    @test (z.total,z.within,z.control_mix,z.cohort_mix)==(1,0,1,0)
    @test eventchange(s,2,1).control_mix == -1
    @test only(z.paths).nc==2
end

end
