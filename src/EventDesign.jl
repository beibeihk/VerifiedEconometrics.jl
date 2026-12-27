# Include directly in VerifiedEconometrics. No estimator or table dependency.
export eventdid

const _EventRow = @NamedTuple{id::Int64, time::Int64, cohort::Int64, y::Int64}
const _EventCell = @NamedTuple{
    g::Int64, event::Int64, t::BigInt, base::Int64, status::Symbol, nt::Int, nc::Int,
    a::Union{Missing,BigInt}, b::Union{Missing,BigInt},
    estimate::Union{Missing,Rational{BigInt}}, used::Bool
}
const _EventEffect = @NamedTuple{
    event::Int64, status::Symbol, estimate::Union{Missing,Rational{BigInt}},
    cohorts::Vector{Int64}, weight::Int
}

function _event_i64(x, label)
    x isa Integer && !(x isa Bool) && typemin(Int64) <= x <= typemax(Int64) ||
        throw(ArgumentError("$label must be a signed 64-bit integer value"))
    Int64(x)
end

function _event_panel(id, time, cohort, y)
    all(v -> v isa AbstractVector, (id, time, cohort, y)) ||
        throw(ArgumentError("id, time, cohort and y must be vectors"))
    isempty(id) && throw(ArgumentError("empty panel"))
    length(id) == length(time) == length(cohort) == length(y) ||
        throw(DimensionMismatch("id, time, cohort and y lengths differ"))
    panel = _EventRow[]
    sizehint!(panel, length(id))
    for (i, t, g, v) in zip(id, time, cohort, y)
        row = (id=_event_i64(i, "id"), time=_event_i64(t, "time"),
               cohort=_event_i64(g, "cohort"), y=_event_i64(v, "y"))
        row.time > 0 || throw(ArgumentError("time must be positive"))
        row.cohort >= 0 || throw(ArgumentError("cohort must be nonnegative"))
        push!(panel, row)
    end
    sort!(panel; by=r -> (r.id, r.time))
    lo, hi = extrema(r -> r.time, panel)
    # Do not create a time grid before validating the dates. A gap may be huge.
    prev = first(panel)
    prev.time == lo || throw(ArgumentError("unbalanced panel"))
    for i in 2:length(panel)
        r = panel[i]
        if r.id == prev.id
            r.time != prev.time || throw(ArgumentError("duplicate (id, time)"))
            r.time - prev.time == 1 || throw(ArgumentError("nonconsecutive periods"))
            r.cohort == prev.cohort || throw(ArgumentError("cohort changes within unit"))
        else
            prev.time == hi && r.time == lo || throw(ArgumentError("unbalanced panel"))
        end
        prev = r
    end
    prev.time == hi || throw(ArgumentError("unbalanced panel"))
    panel, lo, hi
end

# Complete unit histories make cohort sizes time-invariant. Store each positive
# cohort once. A suffix contains all never-treated units plus the later cohorts.
function _event_totals(panel, lo, hi)
    periods = Int(hi - lo + 1)
    sizes = Dict{Int64,Int}()
    sums = Dict{Int64,Vector{BigInt}}()
    for r in panel
        g = r.cohort
        if r.time == lo
            sizes[g] = get(sizes, g, 0) + 1
        end
        series = get!(sums, g) do
            zeros(BigInt, periods)
        end
        series[r.time - lo + 1] += r.y
    end
    positive = sort!(Int64[g for g in keys(sizes) if g > 0])
    targets = filter(g -> lo <= g <= hi, positive)
    counts = zeros(Int, length(positive)+1)
    tails = Vector{Vector{BigInt}}(undef, length(counts))
    counts[end] = get(sizes, 0, 0)
    tails[end] = get(sums, 0, zeros(BigInt, periods))
    for j in reverse(eachindex(positive))
        g = positive[j]
        counts[j] = counts[j+1] + sizes[g]
        tails[j] = tails[j+1] .+ sums[g]
    end
    (; sizes, sums, positive, targets, counts, tails)
end

function _event_cell(data, lo, hi, g, event, controls, scale)
    base = g - 1
    t = big(g) + event
    nt = data.sizes[g]
    # Integer onset > max(t,g-1) excluding g is exactly onset > max(t,g).
    # This excludes other already-treated units even for a pre-period contrast.
    index = controls === :never ? length(data.counts) :
            searchsortedlast(data.positive, max(t, big(g))) + 1
    nc = data.counts[index]
    status = event == -1 ? :reference :
             base < lo ? :no_base :
             !(lo <= t <= hi) ? :outside :
             nc == 0 ? :no_controls : :ok
    if status === :ok
        j, k = Int(t - lo + 1), Int(base - lo + 1)
        a = data.sums[g][j] - data.sums[g][k]
        b = data.tails[index][j] - data.tails[index][k]
        estimate = (a * nc - b * nt) // (big(nt) * nc * scale)
    else
        a = b = estimate = missing
    end
    (; g, event, t, base, status, nt, nc, a, b, estimate, used=false)
end

"""
    eventdid(id, time, cohort, y; events, controls=:notyet, composition=:available, scale=1)

Exact, unweighted group-time DID for balanced consecutive integer periods.
All raw values must fit Int64. A zero onset denotes never treated. Only onsets
inside the sample are targets. Outcomes are integer ticks of size 1/scale.

Each cell compares g+event with g-1. Controls are never-treated units alone
(:never), or also units still untreated at both endpoints outside g (:notyet).
The status precedence is :reference (event -1), :no_base, :outside,
:no_controls, :ok. All counts describe the selection rule, including when
endpoints are unavailable. Only :ok cells have changes and estimates.

:available combines supported cohorts separately at each event. :common uses
the intersection across all requested events except -1. Weights are the
numbers of treated units. Reference or unsupported effects have missing
estimates, empty cohorts and zero weight. No inference is performed.
"""
function eventdid(id, time, cohort, y; events, controls=:notyet, composition=:available, scale=1)
    controls === :never || controls === :notyet ||
        throw(ArgumentError("controls must be :never or :notyet"))
    composition === :available || composition === :common ||
        throw(ArgumentError("composition must be :available or :common"))
    scale = _event_i64(scale, "scale")
    scale > 0 || throw(ArgumentError("scale must be positive"))
    events isa AbstractVector && !isempty(events) ||
        throw(ArgumentError("events must be a nonempty integer vector"))
    events = Int64[_event_i64(e, "event") for e in events]
    allunique(events) || throw(ArgumentError("duplicate event"))
    panel, lo, hi = _event_panel(id, time, cohort, y)
    data = _event_totals(panel, lo, hi)
    width = length(data.targets)
    common = trues(width)
    cells, effects = _EventCell[], _EventEffect[]
    for event in events
        for (j, g) in enumerate(data.targets)
            c = _event_cell(data, lo, hi, g, event, controls, scale)
            push!(cells, c)
            if event != -1 && c.status !== :ok
                common[j] = false
            end
        end
    end
    for (i, event) in enumerate(events)
        cohorts = Int64[]
        weight = 0
        weighted = big(0) // big(1)
        for j in 1:width
            k = (i-1)*width + j
            c = cells[k]
            c.status === :ok || continue
            composition === :common && !common[j] && continue
            cells[k] = merge(c, (; used=true))
            push!(cohorts, c.g)
            weight += c.nt
            weighted += c.nt * (c.estimate::Rational{BigInt})
        end
        status = event == -1 ? :reference : weight == 0 ? :unsupported : :ok
        estimate = weight == 0 ? missing : weighted / big(weight)
        push!(effects, (; event, status, estimate, cohorts, weight))
    end
    (; panel, events, controls, composition, scale, cells, effects)
end
