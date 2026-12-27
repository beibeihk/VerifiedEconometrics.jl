"""Optional stdlib-only entry point for the event contract, loaded by include."""
module VerifiedEvents
include("EventDesign.jl")
include("EventContract.jl")
include("EventInference.jl")
end
