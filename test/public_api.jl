using Test
import VerifiedEconometrics as VE

@testset "Public API and docstrings" begin
    # The API reference doubles as an explicit inventory. Accidental additions
    # and removals must be reviewed alongside the compatibility commitment.
    doc = read(joinpath(@__DIR__, "..", "docs", "src", "api.md"), String)
    entries = String[]
    for block in eachmatch(r"(?ms)^```@docs\r?\n(.*?)^```", doc)
        append!(entries, split(block[1]))
    end
    api = Set(Symbol(last(split(entry,'.'))) for entry in entries)
    @test length(entries) == length(api) == 36
    @test setdiff(Set(names(VE)), Set([:VerifiedEconometrics])) == api
    for entry in entries
        name = Symbol(last(split(entry, '.')))
        @test Base.ispublic(VE,name)
        @test Base.isexported(VE,name) == !occursin('.',entry)
        @test Base.Docs.hasdoc(VE,name)
    end
end

@testset "Replay and proof checking are distinct" begin
    plan = sampleplan(:iv)
    data = synthetic(:iv)
    key = planid(plan,data)
    bad = joinpath(@__DIR__, "missing-python-executable")
    @test_throws ArgumentError proveplan(plan,data; expect=key, python=bad)
    withenv("VE_PYTHON"=>bad) do
        @test_throws ArgumentError proveplan(plan,data; expect=key)
    end
    # This is a subprocess integration test. CI and local runs can also use
    # a trusted VE_PYTHON override. No Lean executable should be consulted.
    withenv("VE_LEAN"=>bad) do
        mktempdir() do tmp
            dst = joinpath(tmp,"audit")
            audit = proveplan(plan,data; expect=key, out=dst)
            @test audit.result.fit.coef[1] == 5//2
            @test occursin("\"replay\": \"checked\"",audit.receipt)
            @test occursin("\"lean\": \"not run\"",audit.receipt)
            @test read(joinpath(dst,"proofs","Audit.lean"),String) == audit.source
            @test read(joinpath(dst,"input.ve1"),String) == audit.result.evidence
        end
    end
end
