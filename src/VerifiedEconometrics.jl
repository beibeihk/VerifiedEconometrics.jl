"""Exact estimators and independent replay for small, auditable econometric designs."""
module VerifiedEconometrics

using CSV, DataFrames, FixedEffectModels, LinearAlgebra
import CondaPkg

# Resolve only on the replay path. Never activate the environment globally.
function _managed_python()
    try
        path = CondaPkg.which("python")
        isnothing(path) && error("No Python executable in the managed environment")
        return path
    catch err
        err isa InterruptException && rethrow()
        @error "Could not provision Python for replay. Set VE_PYTHON to a Python 3.11+ executable or pass python=... to proveplan."
        rethrow()
    end
end
include("CycleWitness.jl")
include("DecimalProof.jl")
include("HighDimensional.jl")
include("ExactPanel.jl")
include("Inference.jl")
include("EventDesign.jl")
include("EventContract.jl")
include("EventInference.jl")
include("ExactIV.jl")
include("CrossFit.jl")
include("ResearchPlan.jl")

# This small demonstration uses exact tenths. No rational reconstruction
# from a binary floating point outcome is needed.
function read_panel(path)
    df = CSV.read(path, DataFrame; types=Dict(:outcome => String))
    @assert names(df) == ["firm", "period", "x", "outcome"]
    @assert nrow(df) == 30
    @assert df.firm == repeat(1:6; inner=5)
    @assert df.period == repeat(1:5; outer=6)
    @assert df.x == df.period .- 1
    @assert all(occursin(r"^[0-9]+\.[0-9]$", s) for s in df.outcome)
    df.y10 = [parse(Int, replace(v, "." => "")) for v in df.outcome]
    df.outcome = df.y10 ./ 10
    df
end

function fit_example(df)
    model = reg(df, @formula(outcome ~ x + fe(firm)), Vcov.cluster(:firm))
    (; beta=only(coef(model)), se=only(stderror(model)), n=nobs(model))
end

# A rational witness is only a suggestion. Its correctness must be checked
# against the original input, not inferred from this program's success.
function witness(df)
    a = big(0)
    b = big(0)
    c = big(0)
    xx = BigInt[]
    xy = BigInt[]
    for g in groupby(df, :firm)
        u = big.(g.x) .- 2
        v = big.(g.y10)
        @assert sum(v) % 5 == 0
        v .-= sum(v) ÷ 5
        push!(xx, sum(u .* u))
        push!(xy, sum(u .* v))
        a += last(xx)
        b += last(xy)
        c += sum(v .* v)
    end
    @assert a > 0
    k = b // a
    scores = xy .- k .* xx
    G, N = length(scores), nrow(df)
    cr1 = (big(G) // (G-1)) * ((N-1) // (N-2))
    variance = cr1 * sum(abs2, scores) / (100 * a^2)
    (; a,b,c, beta=k / 10, variance, scores)
end

# Compose pre-fit and post-fit masks in original event-time order.
# This reference routine is independent of EventStudyInteracts.jl.
function retained_indices(pre::AbstractVector{Bool}, post::AbstractVector{Bool})
    slots = findall(pre)
    length(slots) == length(post) || throw(DimensionMismatch("post-fit mask length"))
    slots[post]
end

function run_example(input,output)
    BLAS.set_num_threads(1)
    df=read_panel(input)
    m=fit_example(df)
    w=witness(df)
    @assert isfinite(m.beta) && isfinite(m.se) && m.se >= 0
    # Only bounded integer fields cross from the estimator to the checker.
    open(output,"w") do io
        println(io, "n,betaMicro,seMicro,varNum,varDen")
        println(io, join([m.n,round(Int, m.beta*10^6),round(Int,m.se*10^6),
                          numerator(w.variance),denominator(w.variance)],","))
    end
    println("Julia ", VERSION, " · FixedEffectModels ", pkgversion(FixedEffectModels))
    println("N=",m.n, " beta=",m.beta," firm_clustered_se=",m.se)
    println("A=",w.a," B=",w.b," C=",w.c, " exact_beta=",w.beta,
            " CR1_variance=",w.variance)
    println("scores (tenths) = ",join(w.scores,", "))
    println("reported estimate is rounded to 6 decimal places")
end

end

if abspath(PROGRAM_FILE) == @__FILE__
    VerifiedEconometrics.run_example(ARGS[1], ARGS[2])
end
