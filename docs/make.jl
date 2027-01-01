using Documenter, VerifiedEconometrics

pages = ["Getting started" => "index.md", "Public API" => "api.md"]
if isfile(joinpath(@__DIR__, "src", "coverage.md"))
    push!(pages, "Test coverage" => "coverage.md")
end

makedocs(
    sitename = "VerifiedEconometrics.jl",
    modules = [VerifiedEconometrics],
    checkdocs = :public,
    checkdocs_ignored_modules = [VerifiedEconometrics.CycleWitness],
    pages = pages,
    format = Documenter.HTML(prettyurls = false, repolink = "https://github.com/beibeihk/VerifiedEconometrics.jl"),
    remotes = nothing,
)
