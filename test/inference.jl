@testset "Strict signed cells, squared SE and inverse CR1" begin
    id=repeat(1:6;inner=5)
    t=repeat(1:5;outer=6)
    X=reshape(t,:,1)
    y=t.//2+id
    r=exactfit(y,X;fes=(id,),cluster=id)
    @test certifycell(r,1,"0","0.00").beta==:inconclusive
    @test certifycell(r,1,"1","0").beta==:inconclusive
    @test certifycell(r,1,"0.5","0").beta==:certified
    @test certifycell(r,1,"0.5","0.001").se==:contradicted
    @test compatible_dof(r,[1],["0.000"])==1:29
    @test isempty(compatible_dof(r,[1],["0.001"]))
    @test ismissing(only(clusterinfer(r).p))
    @test_throws ArgumentError certifycell(r,1,"0.5","-0.1")
    @test_throws ArgumentError certifycell(r,1,"0.5","NaN")
    @test_throws ArgumentError certifycell(highdimfit(y,X;fes=(id,),cluster=id),1,"0.5","0")
    rng=MersenneTwister(918)
    for j in 1:16
        s=exactfit(rand(rng,-12:12,30),X;fes=(id,),cluster=id)
        inf=clusterinfer(s)
        @test inf.df==5 && 0<only(inf.p)<=1
        @test inf.tcrit≈2.57058183563631 atol=1e-10
        @test only(inf.lo)<only(s.coef)<only(inf.hi)
        k=round(Int,100*only(s.se))
        printed=string(div(k,100),".",lpad(string(k%100),2,'0'))
        valid=compatible_dof(s,[1],[printed])
        brute=[a for a=1:29 if (2k-1)^2<200^2*s.uncorrected[1,1]*(6//5)*(29//(30-a))<(2k+1)^2]
        @test collect(valid)==brute
        @test 2 in valid
    end
end
