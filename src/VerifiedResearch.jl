"""Standard-library entry for small, exact research contracts without the regression dependencies."""
module VerifiedResearch
# Standalone source-only entry point. No package manager is loaded here.
_managed_python() = something(Sys.which("python3"), Sys.which("python"), "python")
include("EventDesign.jl")
include("EventContract.jl")
include("EventInference.jl")
include("ExactIV.jl")
include("CrossFit.jl")
include("ResearchPlan.jl")
end
