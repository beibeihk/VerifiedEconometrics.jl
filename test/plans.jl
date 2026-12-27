using Test
include("../examples/synthetic.jl")
@testset "Agent proposals, pinned requests and postconditions" begin
    locks=(
        did=("did y=y id=id time=t cohort=g events=-1,0,1 controls=notyet composition=available scale=1 cluster=c correction=cr1",
             "6dd35813038b9dd5392b90def35fafa44d7e915da68b81eab68de1bbf246873b"),
        iv=("iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1",
            "0ce7ccc68f37d7928162aeceba5d0680380acc3be3252ec85d472ae7a02a80b6"),
        dml=("dml y=y d=d x=x fold=f lambda=0 cluster=c correction=cr1",
             "f653a6a76ff86399f539d5922e2c017ce18b97c1fde9104d89397e23aca7ee4c"))
    for method in keys(locks)
        text,key=locks[method]
        data=synthetic(method)
        # Replay the recorded agent response without calling a model service.
        plan=proposeplan("拟合已声明的模型",keys(data)) do prompt
            @test occursin("拟合已声明的模型",prompt)
            @test !occursin(string(data.y),prompt)
            read(joinpath(@__DIR__,"..","examples","proposals",string(method)*".plan"),String)
        end
        @test plan.text==text
        @test planid(plan,data)==key
        @test planid(plan,merge(data,(unused=[21],)))==key
        result=runplan(plan,data;expect=key)
        @test result.id==key
        if method==:did
            @test result.fit.inference.vcov==[1 3; 3 9]
            @test eventcontrast(result.fit.inference,0,1).variance==4
        elseif method==:iv
            @test result.fit.coef==[5//2,0]
            @test result.fit.vcov[1,1]==35//192
        else
            @test result.fit.beta==31//20
            @test result.fit.variance==2211//10000
        end
        alt=ResearchPlan(replace(text,"cr1"=>"cr0"))
        @test_throws ArgumentError runplan(alt,data;expect=key)
        @test_throws ArgumentError runplan(plan,data;expect="wrong")
        @test_throws ArgumentError runplan(plan,merge(data,(y=Float64.(data.y),)))
        @test_throws ArgumentError runplan(plan,merge(data,(y=data.y[2:end],)))
        @test_throws ArgumentError runplan(plan,merge(data,(y=fill(true,length(data.y)),)))
        @test_throws ArgumentError planid(plan,(y=data.y,))
        @test_throws ArgumentError proposeplan(_->text,"",[:y])
        for bad in (text*" junk=1",text*"\nrun()",replace(text,"y=y"=>"y=c"),
                    replace(text,"cr1"=>"hc1"),replace(text,"y=y"=>"y=y+1"),"REFUSE")
            @test_throws ArgumentError ResearchPlan(bad)
        end
        data.y[1]+=1
        @test_throws ArgumentError runplan(plan,data;expect=key)
        mktempdir() do dir
            dest=joinpath(dir,"demo.ve1")
            @test writeaudit(dest,result)==dest
            @test_throws ArgumentError writeaudit(dest,result)
            @test read(dest,String)==result.evidence
        end
        if haskey(ENV,"VE_PLAN_TEST_OUTPUT")
            writeaudit(joinpath(ENV["VE_PLAN_TEST_OUTPUT"],string(method)*".ve1"),result)
        end
    end
    @test_throws ArgumentError ResearchPlan(replace(locks.iv[1],"intercept=1"=>"intercept=true"))
    @test_throws ArgumentError ResearchPlan(replace(locks.dml[1],"lambda=0"=>"lambda=-1"))
    @test_throws ArgumentError ResearchPlan(replace(locks.did[1],"-1,0,1"=>"-1"))
    @test_throws ArgumentError ResearchPlan(replace(locks.did[1],"-1,0,1"=>"0,0"))
    @test_throws ArgumentError ResearchPlan(replace(locks.did[1],"scale=1"=>"scale=01"))
    @test_throws ArgumentError runplan(sampleplan(:did),merge(synthetic(:did),(c=collect(1:12),)))
end

@testset "Alternative plans" begin
    d=synthetic(:dml)
    p=ResearchPlan(replace(sampleplan(:dml).text,"lambda=0"=>"lambda=1"))
    r=runplan(p,d)
    @test r.fit.beta==143//82
    @test r.fit.variance==367206//2825761

    a=[1,-1,1,-1,1,-1,1,-1]
    b=[1,1,-1,-1,1,1,-1,-1]
    x=[1,1,1,1,-1,-1,-1,-1]
    d1=2a+3b+5x+a.*x .+ 1
    d2=-a+2b+4x+3b.*x .+ 2
    y=2d1-3d2+4x+a.*b+2a.*x-3b.*x+5a.*b.*x .+ 6
    joint=ResearchPlan("iv y=y d=d1,d2 z=a,b,ab x=x intercept=1 cluster=c correction=cr0")
    v=runplan(joint,(;y,d1,d2,a,b,ab=a.*b,x,c=[9,4,3,0,9,4,3,0]))
    @test v.fit.coef==[2,-3,6,4]
    @test v.fit.factor==1
    panel=ResearchPlan("did y=y id=id time=t cohort=g events=-2,-1,0,1 controls=never composition=common scale=10 cluster=id correction=cr0")
    id=repeat(1:5;inner=5)
    t=repeat(1:5;outer=5)
    g=[3,3,5,0,0][id]
    y=[100u+10s+(h>0 && s>=h ? (h==3 ? 20 : 80) : 0)+u*s for (u,s,h) in zip(id,t,g)]
    q=runplan(panel,(;id,t,g,y))
    @test q.fit.inference.estimates==[3//10,17//10,14//10]
    @test q.fit.inference.factor==1
    if haskey(ENV,"VE_PLAN_TEST_OUTPUT")
        for (name,result) in (("did_common",q),("iv_multi",v),("dml_ridge",r))
            writeaudit(joinpath(ENV["VE_PLAN_TEST_OUTPUT"],name*".ve1"),result)
        end
    end
end
