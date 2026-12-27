using VerifiedEconometrics

# Four people observed in three periods. People 1 and 2 start treatment
# in period 2. A zero onset indicates a never-treated person.
let
    id = repeat(1:4; inner=3)
    t = repeat(1:3; outer=4)
    g = [2, 2, 0, 0][id]
    y = [0, 2, 5, 0, 6, 7, 0, 0, 5, 0, 2, 1]
    plan = EventContract(events=[-1, 0, 1], controls=:never)
    design = runevent(plan, id, t, g, y)
    @assert ismissing(design.effects[1].estimate)  # omitted reference
    @assert checkevent(plan, id, t, g, y, design)

    # This example uses two clusters to make the covariance easy to check.
    labels = Dict(1 => 10, 2 => 20, 3 => 10, 4 => 20)
    q = eventinference(design; clusters=labels)
    @assert q.estimates == [3, 3]
    @assert q.vcov == [1 3; 3 9]
    change = eventcontrast(q, 0, 1)
    @assert change.estimate == 0
    @assert change.variance == 1 + 9 - 2 * 3
    println("DID effects = ", q.estimates, ", SE of the change = ", change.se)
end
