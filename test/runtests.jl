using Test, Random, LinearAlgebra, VerifiedEconometrics
include("highdim.jl")
include("exact.jl")
include("inference.jl")
include("eventdesign.jl")
include("contract.jl")
include("event_inference.jl")
include("iv.jl")
include("crossfit.jl")
include("plans.jl")
include("certificates.jl")
include("public_api.jl")

@testset "Installed API examples" begin
    for file in ("iv.jl", "did.jl", "dml.jl")
        include(joinpath(@__DIR__, "..", "examples", file))
    end
    @test pkgversion(VerifiedEconometrics) == v"1.0.0"
end
