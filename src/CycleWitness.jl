"""
Exact one-regressor witnesses for two categorical fixed effects.

The observation list is a bipartite multigraph. Columns of D are the two
sets of indicator variables. Never form D, D'D, or an explicit cycle basis.
"""
module CycleWitness

export build, project, edge_blocks, ForestWitness

# Int128 is sufficient for any signed sum of at most typemax(Int) ordinary
# 64-bit inputs. Larger or abstract integer inputs take the BigInt path.
const Narrow = Union{Bool, Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64}
_arith(::Type{T}) where T = T <: Narrow ? Int128 : BigInt
_add(a::Int128, b::Int128) = Base.Checked.checked_add(a,b)
_add(a::BigInt, b::BigInt) = a+b
_sub(a::Int128, b::Int128) = Base.Checked.checked_sub(a,b)
_sub(a::BigInt, b::BigInt) = a-b
_neg(a::Int128) = Base.Checked.checked_neg(a)
_neg(a::BigInt) = -a

"""The first six fields are the public evidence. Treat all arrays as read-only."""
struct ForestWitness{F<:Integer,P<:Integer,Z<:Integer}
    identified::Bool
    w::Vector{Int}
    contrast::Z
    firm_potential::Dict{F,Z}
    time_potential::Dict{P,Z}
    ncomponents::Int
    left::Vector{Int}
    right::Vector{Int}
    tree::BitVector
    parent_edge::Vector{Int}
    order::Vector{Int}
end

# Distinct namespaces even if an employer ID and a year have the same value.
function _compress(ids::AbstractVector{T}, base::Int) where T
    map = Dict{T,Int}()
    dense = Vector{Int}(undef,length(ids))
    for i in eachindex(ids)
        dense[i] = get!(map, ids[i], base + length(map) + 1)
    end
    dense, map
end

function _adjacency(left, right, nv)
    n = length(left)
    m = Base.Checked.checked_mul(2,n)
    deg = zeros(Int,nv)
    for j in eachindex(left)
        deg[left[j]] += 1
        deg[right[j]] += 1
    end
    # Bucketed root order: prefer hubs, break ties by first compressed ID.
    heads = zeros(Int, maximum(deg))
    links = zeros(Int,nv)
    for v in nv:-1:1
        links[v] = heads[deg[v]]
        heads[deg[v]] = v
    end
    offsets = Vector{Int}(undef,nv+1)
    offsets[1] = 1
    for v in 1:nv
        offsets[v+1] = offsets[v]+deg[v]
        deg[v] = offsets[v]
    end
    ids = Vector{Int}(undef,m)
    for j in eachindex(left)
        a,b = left[j],right[j]
        ids[deg[a]] = j
        ids[deg[b]] = j
        deg[a] += 1
        deg[b] += 1
    end
    offsets,ids,heads,links
end

# Initialize all non-tree coordinates and cancel the unsigned sum at each
# child by assigning its edge to the parent. A root balance must vanish.
function _repair(left,right,tree,parent_edge,order,seed,::Type{Z}) where Z
    balance = zeros(Z,length(order))
    out = zeros(Z,length(left))
    for e in eachindex(left)
        tree[e] && continue
        v = Z(seed[e])
        iszero(v) && continue
        out[e] = v
        a,b = left[e],right[e]
        balance[a] = _add(balance[a],v)
        balance[b] = _add(balance[b],v)
    end
    for i in length(order):-1:1
        a = order[i]
        e = parent_edge[a]
        if e==0
            iszero(balance[a]) || error("nonzero root balance")
        else
            b = left[e]==a ? right[e] : left[e]
            v = _neg(balance[a])
            out[e] = v
            balance[b] = _add(balance[b],v)
        end
    end
    out
end

"""
    project(g, seed)

An exact **oblique** projection onto ker(D'). Keeps seed coordinates on
non-tree edges unchanged and determines the tree coordinates by conservation.
This is not least-squares demeaning. Seed must use the original row order.
"""
function project(g::ForestWitness, seed::AbstractVector{T}) where {T<:Integer}
    Base.require_one_based_indexing(seed)
    length(seed)==length(g.left) || throw(DimensionMismatch("seed length differs from row count"))
    _repair(g.left,g.right,g.tree,g.parent_edge,g.order,seed,_arith(T))
end

function _potentials(ids::Dict{K,Int}, value::Vector{V}) where {K,V}
    out = Dict{K,V}()
    sizehint!(out,length(ids))
    for (k,i) in ids
        out[k] = value[i]
    end
    out
end

"""
    build(firm, period, x)

Check identifiability of one slope in y ~ x + firm FE + period FE on
the supplied nonempty sample. All inputs are one-based integer vectors.

If identified, w is a signed fundamental cycle with D'w = 0 and
x'w = contrast > 0. Use w/contrast for a normalized witness, not as
an estimator. Otherwise w is zero and the two dictionaries exactly
decompose x on every edge. Parallel edges and disconnected components
are allowed. A forest with no cycles cannot identify a slope.
"""
function build(firm::AbstractVector{<:Integer},period::AbstractVector{<:Integer},
               x::AbstractVector{T}) where {T<:Integer}
    Base.require_one_based_indexing(firm,period,x)
    n = length(x)
    length(firm)==n==length(period) || throw(DimensionMismatch("firm, period and x must align"))
    n>0 || throw(ArgumentError("empty estimation sample"))
    left, fm = _compress(firm,0)
    right, tm = _compress(period,length(fm))
    _build(left,right,fm,tm,x,_arith(T))
end

function _build(left,right,fm,tm,x,::Type{Z}) where {Z<:Integer}
    n = length(x)
    nv = Base.Checked.checked_add(length(fm),length(tm))
    offsets,ids,heads,links = _adjacency(left,right,nv)
    level = fill(-1,nv)
    parent_edge = zeros(Int,nv)
    order = Vector{Int}(undef,nv)
    tree = falses(n)
    value = zeros(Z,nv)
    front,back,components = 1,0,0
    for d in length(heads):-1:1
        root = heads[d]
        while root != 0
            if level[root]<0
                components += 1
                level[root]=0
                back+=1
                order[back]=root
                while front<=back
                    a=order[front]
                    front+=1
                    for j in offsets[a]:offsets[a+1]-1
                        e=ids[j]
                        b=left[e]==a ? right[e] : left[e]
                        level[b]<0 || continue
                        level[b]=level[a]+1
                        value[b]=_sub(Z(x[e]),value[a])
                        parent_edge[b]=e
                        tree[e]=true
                        back+=1
                        order[back]=b
                    end
                end
            end
            root=links[root]
        end
    end
    # On each chord, x - D*value is its fundamental cycle's contrast.
    # Inspect every such contrast without ever materializing all cycles.
    pivot,bestdepth=0,typemax(Int)
    best,orientation=zero(Z),0
    for e in eachindex(left)
        tree[e] && continue
        a,b=left[e],right[e]
        delta=_sub(_sub(Z(x[e]),value[a]),value[b])
        iszero(delta) && continue
        mag=delta<0 ? _neg(delta) : delta
        depth=level[a]+level[b]
        if mag>best || (mag==best && depth<bestdepth)
            pivot,bestdepth=e,depth
            best,orientation=mag,(delta<0 ? -1 : 1)
        end
    end
    w=zeros(Int,n)
    if pivot!=0
        w[pivot]=orientation
        # A single chord lifts to one simple cycle, including a length-2
        # cycle when the chord is parallel to a tree edge.
        w=Int.(_repair(left,right,tree,parent_edge,order,w,Int128))
    end
    ForestWitness(pivot!=0,w,best,_potentials(fm,value),_potentials(tm,value),
                  components,left,right,tree,parent_edge,order)
end

"""
    edge_blocks(g::ForestWitness) -> Vector{Int}

Label observation edges by the vertex-biconnected block containing them.
A bridge is labeled 0. Nontrivial blocks are labeled 1:K in DFS completion
order. Two cycles meeting only at a cut vertex receive different labels.
Parallel edges are distinct observations and can form a length-two cycle.
This method uses explicit edge storage and no recursion.
"""
function edge_blocks(g::ForestWitness)
    left,right=g.left,g.right
    n,nv=length(left),length(g.order)
    offsets,adj,_,_=_adjacency(left,right,nv)
    # Each open DFS frame is (u, cursor[u], incoming[u]); the caller can
    # be recovered from the opposite endpoint of the incoming tree edge.
    cursor=copy(offsets)
    incoming=zeros(Int,nv)
    discover=zeros(Int,nv)
    low=zeros(Int,nv)
    labels=zeros(Int,n)
    pending=Int[]
    sizehint!(pending,n)
    stamp,block=0,0
    for root in 1:nv
        discover[root]==0 || continue
        stamp+=1
        discover[root]=low[root]=stamp
        u=root
        while true
            if cursor[u]<offsets[u+1]
                e=adj[cursor[u]]
                cursor[u]+=1
                # Skip the entering edge, not every edge back to the parent.
                e==incoming[u] && continue
                v=left[e]==u ? right[e] : left[e]
                if discover[v]==0
                    push!(pending,e)
                    incoming[v]=e
                    stamp+=1
                    discover[v]=low[v]=stamp
                    u=v
                elseif discover[v]<discover[u]
                    push!(pending,e)
                    low[u]=min(low[u],discover[v])
                end
                continue
            end
            e=incoming[u]
            e==0 && break
            v=left[e]==u ? right[e] : left[e]
            low[v]=min(low[v],low[u])
            # Strict inequality closes a bridge. Equality closes exactly
            # one cyclic block, including the case where v is a DFS root.
            if low[u]>discover[v]
                pop!(pending)==e || error("unexpected bridge stack")
            elseif low[u]==discover[v]
                block+=1
                while true
                    k=pop!(pending)
                    labels[k]=block
                    k==e && break
                end
            end
            u=v
        end
        isempty(pending) || error("incomplete DFS component")
    end
    labels
end
end
