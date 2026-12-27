# Artificial, hand-checkable inputs only. No dependencies, disk writes or downloads.
function synthetic(kind::Symbol)
    if kind === :did
        id=repeat(1:4;inner=3)
        return (;id,t=repeat(1:3;outer=4),g=[2,2,0,0][id],
                y=[0,2,5,0,6,7,0,0,5,0,2,1],c=[-22,91,-22,91][id])
    elseif kind === :iv
        return (y=[3,4,8,4,10,16],d=[1,2,3,2,4,6],z=[0,0,0,1,1,1],c=[4,5,6,4,5,6])
    elseif kind === :dml
        return (y=[2,4,0,6,2,5,4,8],d=[1,2,0,3,1,1,2,4],x=repeat([0,1],4),
                f=repeat([1,2];inner=4),c=repeat([11,12,21,22];inner=2))
    end
    throw(ArgumentError("unknown synthetic case"))
end

function sampleplan(kind::Symbol)
    path=joinpath(@__DIR__,"proposals",string(kind)*".plan")
    ResearchPlan(chomp(read(path,String)))
end
