@testset "Exact projection, identification and unit trends" begin
    rng=MersenneTwister(4317)
    for it in 1:12
        id=repeat(1:12;inner=6)
        t=repeat(1:6;outer=12)
        cl=div.(id.-1,2).+1
        X=rand(rng,-5:5,72,3)
        y=X*[4,-2,5]+rand(rng,-10:10,72)+id+2t
        take=it%2==1 ? (1:72) : setdiff(1:72,[1,7,42,67])
        opts=(fes=(id[take],t[take]),cluster=cl[take])
        a=highdimfit(y[take],X[take,:];opts...)
        r=exactfit(y[take],X[take,:];opts...)
        @test r.onepass==(it%2==1)
        @test a.coef≈Float64.(r.coef) atol=1e-10
        @test a.vcov≈Float64.(r.vcov) atol=1e-10
        @test a.nclusters==r.nclusters==6
        @test a.denominator==r.denominator==length(take)-9
        @test r.gram*r.coef==r.rhs
        @test all(iszero,sum(r.scores;dims=1))
        flags=(fes=(id,t),cluster=id,trend=t)
        b=balancedfit(y,X;flags...)
        s=exactfit(y,X;flags...)
        @test b.coef≈Float64.(s.coef) atol=1e-10
        @test b.vcov≈Float64.(s.vcov) atol=1e-10
        @test s.denominator==b.denominator==51
        @test exactfit(y+id.*t,X;flags...).coef==s.coef
        @test_throws ArgumentError balancedfit(y,X;fes=(t,id),cluster=id,trend=t)
    end
    f=repeat(1:4;inner=4)
    t=repeat(1:4;outer=4)
    X=reshape(t,:,1)
    y=2t+f
    e=exactfit(y,X;fes=(f,),cluster=f)
    @test e.coef==[2] && iszero(e.vcov[1,1])
    @test_throws ArgumentError exactfit(y,hcat(t,t);fes=(f,),cluster=f)
    @test_throws ArgumentError exactfit(y,X;fes=(f,t),cluster=f)
    @test_throws ArgumentError exactfit(y,X;fes=(f,),cluster=ones(Int,16))
    @test_throws ArgumentError exactfit([missing;y[2:end]],X;fes=(f,),cluster=f)
end
