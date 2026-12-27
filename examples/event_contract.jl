# Synthetic example, five units and five periods. The treatment effect is
# constant *within* each cohort. Only the mix of cohorts changes.
# This example uses the stdlib-only entry point. In an installed package,
# "using VerifiedEconometrics" exposes the same functions.
include(joinpath(@__DIR__,"..","src","VerifiedEvents.jl"))
using .VerifiedEvents

function demo_event()
    id=repeat(1:5;inner=5)
    time=repeat(1:5;outer=5)
    cohort=[3,3,5,0,0][id]
    y=[100i+10t+(g>0 && t>=g ? (g==3 ? 20 : 80) : 0)
       for (i,t,g) in zip(id,time,cohort)]  # ticks of 1/10
    (id,time,cohort,y)
end

function demonstrate(destination=nothing)
    data=demo_event()
    for mode in (:available,:common)
        c=EventContract(events=[-2,-1,0,1], controls=:notyet,composition=mode,scale=10)
        binding=eventid(c,data...)
        result=runevent(c,data...)
        println(mode," input ",binding)
        for z in result.effects
            println("e=",z.event,"  ",z.status,"  ",z.estimate,"  cohorts=",z.cohorts)
        end
        d=eventchange(result,0,1)
        println("change 0 to 1: ",(total=d.total, within=d.within, control_mix=d.control_mix, cohort_mix=d.cohort_mix))
        if destination!==nothing
            writeevent(joinpath(destination,string(mode)),c,data...,result)
        end
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if isempty(ARGS)
        demonstrate()
    else
        ispath(only(ARGS)) && error("choose a fresh destination")
        mkdir(only(ARGS))
        demonstrate(only(ARGS))
    end
end
