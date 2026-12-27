using VerifiedEconometrics

# Two folds of four synthetic observations. Each group stays in one fold.
let
    y = [2, 4, 0, 6, 2, 5, 4, 8]
    d = [1, 2, 0, 3, 1, 1, 2, 4]
    x = repeat([0, 1], 4)
    fold = repeat([1, 2]; inner=4)
    group = repeat([11, 12, 21, 22]; inner=2)

    fit = dmlfit(y, d, x, fold; cluster=group)
    @assert checkdml(y, d, x, fold, fit; cluster=group)
    @assert fit.beta == 31//20
    @assert fit.variance == 2211//10000
    for model in fit.models
        @assert isempty(intersect(group[model.train], group[model.test]))
    end
    # The ridge penalty applies to the control, leaving the intercept free.
    ridge = dmlfit(y, d, x, fold; cluster=group, lambda=1)
    @assert ridge.beta == 143//82
    println("PLR-DML2 = ", fit.beta, ", with ridge = ", ridge.beta)
end
