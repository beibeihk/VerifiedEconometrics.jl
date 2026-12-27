# Only tiny synthetic cases. Avoid the full regression/benchmark suite.
using Test, LinearAlgebra
include("../src/VerifiedResearch.jl")
using .VerifiedResearch
include("event_inference.jl")
include("iv.jl")
include("crossfit.jl")
include("plans.jl")
