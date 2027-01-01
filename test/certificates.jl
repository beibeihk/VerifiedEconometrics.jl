using Test
import VerifiedEconometrics as VE

@testset "Cycle contrasts, bridges and exact projections" begin
    cw = VE.CycleWitness
    # Four-cycle, a bridge and a separate pair of parallel edges.
    f = [1,1,2,2,2,3,3]
    t = [1,2,1,2,3,4,4]
    x = [1,0,0,0,8,1,3]
    g = cw.build(f,t,x)
    @test g.identified && g.ncomponents == 2
    @test sum(x .* g.w) == g.contrast > 0
    blocks = cw.edge_blocks(g)
    @test only(unique(blocks[1:4])) > 0
    @test blocks[5] == 0
    @test blocks[6] == blocks[7] != blocks[1]
    for seed in (x, big.(x) .* big(10)^30)
        z = cw.project(g,seed)
        @test all(sum(z[ids .== j]) == 0 for ids in (f,t) for j in unique(ids))
        @test cw.project(g,z) == z
        @test cw.project(g,seed .+ g.w) == z .+ g.w
    end
    @test_throws DimensionMismatch cw.project(g,[1,2])
    @test_throws ArgumentError cw.build(Int[],Int[],Int[])
    @test_throws DimensionMismatch cw.build(f,t,x[2:end])
    # With no within-cycle contrast the regressor is absorbed exactly.
    absorbed = cw.build(f,t,3f .- t)
    @test !absorbed.identified
    @test all(absorbed.firm_potential[i] + absorbed.time_potential[j] == 3i-j
              for (i,j) in zip(f,t))
end

@testset "Decimal claims, units and evidence" begin
    f = [1,1,2,2]
    t = [1,2,1,2]
    x = [1,-1,-1,1]
    # y ticks are 3x plus firm and year effects. At two ticks per unit
    # the physical slope is exactly 1.5. Integer rounding is a tie.
    p = FEPanel(f,t,copy(x),3x .+ f .+ 2t; yscale=2)
    s = VE.prepare(p)
    @test VE.suggest(s,2) == 150
    @test VE.certify(p,150,2).status == :certified
    @test VE.certify(s,149,2).status == :contradicted
    @test VE.certify_at(s,1,0).status == :inconclusive
    @test VE.certify(s,2,0).status == :inconclusive
    @test_throws ArgumentError VE.certify(s,1,2; scales=())
    @test_throws ArgumentError VE.certify_at(s,1,2; scale=0)
    @test_throws ArgumentError VE.suggest(s,13)
    @test_throws ArgumentError VE.prepare(p; maxiter=-1)
    @test_throws ArgumentError FEPanel(f,t,x,x; effects=:other)
    @test_throws ArgumentError FEPanel(f,t,x,x; xscale=0)
    @test_throws ArgumentError FEPanel(f,t,x,float.(x))
    @test_throws DimensionMismatch FEPanel(f,t,x,x[1:2])
    aliased = VE.prepare(FEPanel(f,t,t,2t))
    @test isnothing(VE.suggest(aliased,1))
    @test VE.certify(aliased,20,1).status == :unidentified
    @test VE.certify(FEPanel(f,t,t,2t; effects=:firm),20,1).status == :certified
    wide = 10^13 .* x
    r = VE.certify_at(VE.prepare(FEPanel(f,t,wide,2wide)),2000,3; scale=10^8)
    @test r.status == :certified && only(r.evidence.stats).hh > typemax(Int128)
    mktempdir() do dir
        for (name,ws) in (("reflect",s),("alias",aliased))
            csv = joinpath(dir,name*".csv")
            file = joinpath(dir,name*".ve2")
            savepanel(csv,ws.panel)
            @test_throws ArgumentError savepanel(csv,ws.panel)
            loaded = loadpanel(csv; yscale=ws.panel.yscale)
            @test loaded.y == ws.panel.y && loaded.yscale == ws.panel.yscale
            res = VE.certify(ws,150,2)
            writecertificate(file,csv,ws,res)
            lines = readlines(file)
            @test length(lines) == 5
            @test startswith(first(lines),"VE2,$name,twoway,4,")
            @test_throws ArgumentError writecertificate(file,csv,ws,res)
        end
        @test_throws ArgumentError writecertificate(joinpath(dir,"other"),
            joinpath(dir,"alias.csv"),s,VE.certify(s,150,2))
        malformed = joinpath(dir,"bad.csv")
        write(malformed,"firm,period,x,y\n1,1,1.1,2\n")
        @test_throws ArgumentError loadpanel(malformed)
        write(malformed,"incorrect header\n")
        @test_throws ArgumentError loadpanel(malformed)
    end
    p.x[1] += 1
    @test_throws ArgumentError VE.certify_at(s,150,2)
end

@testset "Reference fixture and original mask positions" begin
    df = VE.read_panel(joinpath(@__DIR__,"..","fixtures","panel.csv"))
    m = VE.fit_example(df)
    w = VE.witness(df)
    @test m.n == 30 && m.beta ≈ 2
    @test w.beta == 2 && sum(w.scores) == 0
    @test m.se^2 ≈ Float64(w.variance)
    @test VE.retained_indices(Bool[0,1,1,0,1],Bool[1,0,1]) == [2,5]
    @test_throws DimensionMismatch VE.retained_indices(Bool[0,1],Bool[])
end
