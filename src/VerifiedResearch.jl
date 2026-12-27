"""Standard-library entry for small, exact research contracts without the regression dependencies."""
module VerifiedResearch
include("EventDesign.jl")
include("EventContract.jl")
include("EventInference.jl")
include("ExactIV.jl")
include("CrossFit.jl")
include("ResearchPlan.jl")
end
