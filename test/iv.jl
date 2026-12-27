using Test, LinearAlgebra
if !isdefined(@__MODULE__, :exactiv)
    include(joinpath(@__DIR__, "..", "src", "ExactIV.jl"))
end

@testset "IV hand-calculated Wald ratio and clustered variance" begin
    y = [3,4,8,4,10,16]
    d = [1,2,3,2,4,6]
    z = [0,0,0,1,1,1]
    cluster = [4,5,6,4,5,6]
    r = exactiv(y,d,z; cluster)
    @test checkiv(r,y,d,z; cluster)
    @test r.coef == [5//2,0]
    @test r.firststage == [2 0; 2 1]
    @test r.fitted[:,1] == [2,2,2,4,4,4]
    @test r.residuals == [1//2,-1,1//2,-1,0,1]
    @test r.clusters == [4,5,6]
    @test r.cluster_ids == [1,2,3,1,2,3]
    @test r.scores == [-3 -1//2; -2 -1; 5 3//2]
    @test r.influence == [-1//4 2//3; 1//6 -2//3; 1//12 0]
    @test r.uncorrected == [7//72 -5//18; -5//18 8//9]
    @test r.factor == 15//8
    @test r.vcov == [35//192 -25//48; -25//48 5//3]
    @test r.se ≈ sqrt.([35/192,5/3])
    @test only(r.diagnostics) == (partial_r2=3//8,f=12//5,df1=1,df2=4,status=:ok)
    @test exactiv(y,d,z; cluster, correction=:cr0).vcov == r.uncorrected
    @test exactiv(y.//10,d.//10,z; cluster).coef == r.coef
    @test exactiv(y,d,z).nclusters == length(y)
    @test only(exactiv(y,d,z; intercept=false).coef) == 5//2
    @test exactiv(y,d,z; controls=ones(Int,6), intercept=false, cluster).vcov == r.vcov
    for field in (:firststage,:coef,:residuals,:fitted,:bread,:instrument_inverse,:gram,
                  :scores,:influence,:uncorrected,:vcov,:se,:clusters,:cluster_ids)
        bad = deepcopy(r)
        bad[field][1] += 1
        @test_throws ArgumentError checkiv(bad,y,d,z; cluster)
    end
    for bad in ((;coef=Float64.(r.coef)), (;coef=r.coef[1:1]), (;diagnostics=[]),
                (;factor=1), (;nobs=7), (;correction=:cr0), (;denominator=2))
        @test_throws ArgumentError checkiv(merge(r,bad),y,d,z; cluster)
    end
    @test_throws ArgumentError checkiv(r,y,d,z; cluster, correction=:cr0)
    @test_throws ArgumentError checkiv(r,y,d,z; cluster=[4,5,6,4,6,5])
    @test_throws ArgumentError checkiv(r,y.+1,d,z; cluster)
    @test_throws ArgumentError checkiv(r,y,d.+1,z; cluster)
    @test_throws ArgumentError checkiv(r,y,d,z.+1; cluster)
    @test_throws ArgumentError checkiv((;),y,d,z; cluster)
end

@testset "Overidentified IV with two endogenous regressors and a control" begin
    a = [1,-1,1,-1,1,-1,1,-1]
    b = [1,1,-1,-1,1,1,-1,-1]
    c = [1,1,1,1,-1,-1,-1,-1]
    D = hcat(2a + 3b + 5c + a.*c .+ 1, -a + 2b + 4c + 3b.*c .+ 2)
    Z = hcat(a,b,a.*b)
    u = a.*b + 2a.*c - 3b.*c + 5a.*b.*c
    y = 2D[:,1] - 3D[:,2] + 4c + u .+ 6
    cluster = [9,4,3,0,9,4,3,0]
    r = exactiv(y,D,Z; controls=c, cluster)
    @test checkiv(r,y,D,Z; controls=c, cluster)
    @test r.coef == [2,-3,6,4]
    @test r.residuals == u
    @test r.firststage[:,1:2] == [2 -1; 3 2; 0 0; 1 2; 5 4]
    @test r.diagnostics[1].partial_r2 == 13//14
    @test r.diagnostics[2].partial_r2 == 5//14
    @test r.diagnostics[1].f == 13
    @test r.diagnostics[2].f == 5//9
    @test !iszero(Z'*r.residuals)
    @test iszero(r.fitted'*r.residuals)
    @test r.factor == 7//3
    # Independent small-sample reference using the full n-by-n projection.
    A = Rational{BigInt}.(hcat(Z,ones(Int,8),c))
    X = hcat(D,ones(Int,8),c)
    P = A * inv(A'*A) * A'
    L = (X' * P * X) \ (X' * P)
    @test L * y == r.coef
    S = [cluster[i]==cluster[j] ? u[i]*u[j] : 0 for i in 1:8, j in 1:8]
    @test r.vcov == (7//3).*(L*S*L')
    @test exactiv(y,D,Z*[1 0 -2; 0 1 3; 0 0 2]; controls=c, cluster).vcov == r.vcov
    ix = [5,2,6,7,4,1,3,8]
    @test exactiv(y[ix],D[ix,:],Z[ix,:]; controls=c[ix], cluster=cluster[ix]).vcov == r.vcov
    # A tiny nonzero first stage is not a rank failure or a guarantee of relevance.
    weak = exactiv(y,a+big(10)^25*b,a)
    @test weak.diagnostics[1].partial_r2 == 1//(big(10)^50+1)
end

@testset "IV diagnostic boundaries and rejection cases" begin
    y = [0,2,1,4]
    d = [1,2,3,3]
    z = [0,0,1,1]
    perfect = only(exactiv(y,z,z).diagnostics)
    @test perfect.status === :perfect && ismissing(perfect.f) && perfect.partial_r2 == 1
    sat = only(exactiv(y,d,Matrix{Int}(I,4,3)).diagnostics)
    @test sat.status === :saturated && ismissing(sat.f) && sat.df2 == 0
    @test_throws ArgumentError exactiv(y,d,hcat(z,z))
    @test_throws ArgumentError exactiv(y,d,z; controls=z)
    @test_throws ArgumentError exactiv(y,[1,2,1,2],z)
    @test_throws ArgumentError exactiv(y,hcat(d,d),hcat(z,[0,1,0,1]))
    @test_throws ArgumentError exactiv(y,hcat(d,d),z)
    @test_throws ArgumentError exactiv(y,d,zeros(Int,4,0))
    @test_throws ArgumentError exactiv(y,zeros(Int,4,0),z)
    @test_throws ArgumentError exactiv(y,d,zeros(Int,4,4))
    @test_throws ArgumentError exactiv(y[1:2],d[1:2],z[1:2])
    @test_throws ArgumentError exactiv(Int[],Int[],Int[])
    @test_throws ArgumentError exactiv(y,d,z; cluster=ones(Int,4))
    @test_throws ArgumentError exactiv(y,d,z; cluster=[1,missing,2,2])
    @test_throws ArgumentError exactiv(y,d,z; correction=:unknown)
    @test_throws ArgumentError exactiv(y,d,z; intercept=1)
    @test_throws ArgumentError exactiv(Float64.(y),d,z)
    @test_throws ArgumentError exactiv(y,[1,2,missing,3],z)
    @test_throws ArgumentError exactiv(y,d,[0,0,1//0,1])
    @test_throws DimensionMismatch exactiv(y,d[1:3],z)
    @test_throws DimensionMismatch exactiv(y,d,z; controls=[1,2])
    @test_throws DimensionMismatch exactiv(y,d,z; cluster=[1,2])
end
