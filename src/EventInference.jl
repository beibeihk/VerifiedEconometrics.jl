# Exact conditional inference for EventDesign results. No dependency on the
# regression stack or its regression-specific degrees-of-freedom adjustment.
export eventinference, eventcontrast

function _event_cluster_map(units, clusters)
    ids = first.(units)
    isnothing(clusters) && return Dict(i => i for i in ids)
    clusters isa AbstractDict ||
        throw(ArgumentError("clusters must map each panel id to a cluster id"))
    labels = Dict{Int64,Int64}()
    for (key, value) in clusters
        i = _event_i64(key, "unit id")
        haskey(labels,i) && throw(ArgumentError("duplicate cluster assignment"))
        labels[i] = _event_i64(value, "cluster id")
    end
    issetequal(ids,keys(labels)) ||
        throw(ArgumentError("cluster map must cover exactly the panel ids"))
    labels
end

function _event_check_source(r)
    # A prior result contains mutable arrays. Rebuild the default (permissive)
    # support policy and check its cells again before consuming any aggregates.
    contract = EventContract(; events=r.events, controls=r.controls,
        composition=r.composition, scale=r.scale, require_supported=false)
    checkevent(contract, [x.id for x in r.panel], [x.time for x in r.panel],
               [x.cohort for x in r.panel], [x.y for x in r.panel], r)
end

"""
    eventinference(result; clusters=nothing, correction=:cr1)

One-way cluster sandwich for a checked eventdid or runevent result, treating
cohort memberships, group sizes and aggregation weights as fixed. Pass a
dictionary from unit id to cluster id, or omit it to cluster by unit.

For each included cell, center outcome changes within treated and comparison
groups separately, then multiply by their signed aggregation weights. Pool all
contributions for each cluster *before* computing outer products. The joint
matrix uses the union of participating clusters across supported events.
The factor is G/(G-1) for :cr1 or 1 for :cr0. No regression df correction.

Rows of scores correspond to clusters and columns to events. Only supported
events enter estimates, scores, vcov and se. The effects table retains the
full request, including missing reference and unsupported entries. Each
supported horizon needs two participating clusters. Inspect diagnostics for
cells where either arm has only one cluster. Zero variance is retained as
an arithmetic result, without a test of significance.
"""
function eventinference(r; clusters=nothing, correction=:cr1)
    correction === :cr0 || correction === :cr1 ||
        throw(ArgumentError("use :cr0 or :cr1"))
    _event_check_source(r)
    lo = first(r.panel).time
    units = [(x.id,x.cohort) for x in r.panel if x.time == lo]
    labels = _event_cluster_map(units,clusters)
    y = Dict((x.id,x.time) => big(x.y) for x in r.panel)
    selected = filter(x -> x.status === :ok, r.effects)
    isempty(selected) && throw(ArgumentError("no supported event for inference"))
    events = Int64[x.event for x in selected]
    estimates = Rational{BigInt}[x.estimate for x in selected]
    column = Dict(e => j for (j,e) in enumerate(events))
    # Sparsity reflects design participation, including participants whose
    # centered changes happen to be zero. Never count clusters by nonzero score.
    contributions = [Dict{Int64,Rational{BigInt}}() for _ in events]
    diagnostics = NamedTuple[]
    for c in r.cells
        c.used || continue
        j = column[c.event]
        denom = big(selected[j].weight) * r.scale
        nt, nc = big(c.nt), big(c.nc)
        tx, cx = c.a // nt, c.b // nc
        wt, wc = 1 // denom, -nt // (denom*nc)
        treated, controls = Set{Int64}(), Set{Int64}()
        for (i,h) in units
            k = labels[i]
            if h == c.g
                push!(treated,k)
                w, center = wt, tx
            elseif h == 0 || (r.controls === :notyet && h > max(c.base,c.t))
                push!(controls,k)
                w, center = wc, cx
            else
                continue
            end
            change = y[(i,Int64(c.t))] - y[(i,c.base)]
            contributions[j][k] = get(contributions[j],k,0) + w*(change-center)
        end
        push!(diagnostics, (g=c.g, event=c.event, treated_clusters=length(treated),
                             control_clusters=length(controls)))
    end
    for (e,bycluster) in zip(events,contributions)
        length(bycluster) >= 2 ||
            throw(ArgumentError("event $e has fewer than two participating clusters"))
        _guard(iszero(sum(values(bycluster))), :centering, "event=$e")
    end
    active = sort!(unique(Int64[k for bycluster in contributions for k in keys(bycluster)]))
    G = length(active)
    factor = correction === :cr1 ? big(G)//(G-1) : big(1)//1
    scores = Rational{BigInt}[get(bycluster,k,0) for k in active, bycluster in contributions]
    vcov = [factor * sum(scores[k,i]*scores[k,j] for k in 1:G)
            for i in eachindex(events), j in eachindex(events)]
    se = [sqrt(Float64(vcov[j,j])) for j in eachindex(events)]
    effects = map(r.effects) do q
        j = get(column,q.event,0)
        (event=q.event, status=q.status, estimate=q.estimate,
         variance=j == 0 ? missing : vcov[j,j], se=j == 0 ? missing : se[j],
         nclusters=j == 0 ? 0 : length(contributions[j]))
    end
    (; events, estimates, clusters=active, nclusters=G, correction, factor,
       scores, vcov, se, effects, diagnostics)
end

"""
    eventcontrast(q, first_event, second_event)

Compute the second minus the first estimate using the covariance and cluster
scores from a single eventinference call. This is the total contrast, including
changes in the participating cohorts and controls.
"""
function eventcontrast(q,first_event,second_event)
    function slot(e)
        index = findfirst(==(_event_i64(e,"event")),q.events)
        isnothing(index) && throw(ArgumentError("unknown or unsupported event $e"))
        index
    end
    a, b = slot(first_event), slot(second_event)
    a != b || throw(ArgumentError("use two distinct horizons"))
    estimate = q.estimates[b] - q.estimates[a]
    scores = q.scores[:,b] - q.scores[:,a]
    variance = q.vcov[a,a] + q.vcov[b,b] - q.vcov[a,b] - q.vcov[b,a]
    _guard(iszero(sum(scores)) && variance == q.factor * sum(abs2,scores),
           :contrast_variance,"events=$first_event,$second_event")
    (; estimate, scores, variance, se=sqrt(Float64(variance)))
end
