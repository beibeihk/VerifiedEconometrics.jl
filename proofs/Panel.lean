import Init

/- The trusted specification is fixed. Only the ground literals at the bottom
   of the generated file depend on the canonical panel and the candidate.
   Coordinates are x = 0,...,4. Y is stored as integer tenths.
   The rational competitor has slope p / q and intercept a g / q in tenths.
   Loss is multiplied by q² so that the entire checker uses integers. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Panel

structure Firm where
  id : Nat
  y0 : Int
  y1 : Int
  y2 : Int
  y3 : Int
  y4 : Int

def sq (x : Int) : Int := x * x
def total (f : Firm) : Int := f.y0 + f.y1 + f.y2 + f.y3 + f.y4
def center (f : Firm) : Int := total f / 5
def cross (f : Firm) : Int := -2*f.y0 - f.y1 + f.y3 + 2*f.y4
def score (f : Firm) (k : Int) : Int := cross f - 10*k
def loss (f : Firm) (p q a : Int) : Int :=
  sq (q*f.y0 - a) + sq (q*f.y1 - p - a) + sq (q*f.y2 - 2*p - a) +
  sq (q*f.y3 - 3*p - a) + sq (q*f.y4 - 4*p - a)

/-- Per-firm completing-the-square identity, before the normal equations. -/
theorem expandLoss (f : Firm) (p q a k m : Int) :
    loss f p q a =
    loss f k 1 (m - 2*k) * sq q + 10 * sq (p-k*q) +
    5 * sq (a + 2*p - q*m) - 2*q*(p-k*q)*score f k -
    2*q*(a + 2*p - q*m)*(total f - 5*m) := by
  unfold loss sq score cross total
  grind

def sumF (fs : List Firm) (v : Firm → Int) : Int :=
  (fs.map v).sum

def lossAll (fs : List Firm) (p q : Int) (a : Nat → Int) : Int :=
  sumF fs (fun f => loss f p q (a f.id))

def baseLoss (fs : List Firm) (k : Int) : Int :=
  sumF fs (fun f => loss f k 1 (center f - 2*k))

def penalty (fs : List Firm) (p q : Int) (a : Nat → Int) : Int :=
  sumF fs (fun f => sq (a f.id + 2*p - q*center f))

def exactMeans (fs : List Firm) : Bool :=
  fs.all fun f => total f == 5 * center f

theorem square_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg hn hn

theorem sumNonneg (fs : List Firm) (v : Firm → Int) :
    0 ≤ sumF fs (fun f => sq (v f)) := by
  induction fs with
  | nil => simp [sumF]
  | cons f fs ih =>
    unfold sumF at *
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (square_nonneg _) ih

theorem decompose (fs : List Firm) (p q k : Int) (a : Nat → Int)
    (h : exactMeans fs = true) :
    lossAll fs p q a =
      baseLoss fs k * sq q + (10 * (fs.length : Int)) * sq (p-k*q)
      + 5 * penalty fs p q a - 2*q*(p-k*q)*sumF fs (fun f => score f k) := by
  induction fs with
  | nil => simp [lossAll, baseLoss, sumF, penalty]
  | cons f fs ih =>
    simp only [exactMeans, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have step := ih h.2
    have single := expandLoss f p q (a f.id) k (center f)
    rw [show total f - 5 * center f = 0 by omega] at single
    unfold lossAll baseLoss penalty sumF at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add_one]
    rw [single, step]
    grind

/-- Holds for any number of five-period firms with exactly representable means.
    Instantiating with the six pinned rows below also gives attainability. -/
theorem scoreLowerBound (fs : List Firm) (p q k : Int) (a : Nat → Int)
    (h : exactMeans fs = true)
    (hs : sumF fs (fun f => score f k) = 0) :
    baseLoss fs k * sq q + (10 * (fs.length : Int)) * sq (p-k*q)
      ≤ lossAll fs p q a := by
  have hp : 0 ≤ penalty fs p q a := sumNonneg fs (fun f => a f.id + 2*p - q*center f)
  rw [decompose fs p q k a h, hs, Int.mul_zero, Int.sub_zero]
  omega

/-- n, printed beta and SE in millionths, exact variance as a fraction. -/
structure Claim where
  n : Int
  betaMicro : Int
  seMicro : Int
  varNum : Int
  varDen : Int

def check (fs : List Firm) (c : Claim) : Bool :=
  let g : Int := fs.length
  let n := 5*g
  let xx := 10*g
  let k := c.betaMicro / 100000
  let meat := sumF fs (fun f => sq (score f k))
  -- Check the exact slope and the stated CR1 convention, then check that the
  -- claimed printed SE is strictly within half a unit in the last place.
  exactMeans fs && g > 1 && c.n == n &&
  c.betaMicro == k*100000 && sumF fs (fun f => score f k) == 0 &&
  c.varDen > 0 && c.varNum > 0 && c.seMicro > 0 &&
  c.varNum * 100 * sq xx * (g-1) * (n-2) == c.varDen * g * (n-1) * meat &&
  sq (2*c.seMicro-1) * c.varDen < 4000000000000*c.varNum &&
  4000000000000*c.varNum < sq (2*c.seMicro+1) * c.varDen

-- INSERT_GROUND_DATA

theorem accepted : check panel claim = true := by decide +kernel
theorem exactScore : sumF panel (fun f => score f 20) = 0 := by decide +kernel
theorem exactCenter : exactMeans panel = true := by decide +kernel
theorem varianceWitness :
    sumF panel (fun f => sq (score f 20)) = 2800 ∧
    claim.varNum * 3000 = 29 * claim.varDen ∧
    claim.betaMicro = 2000000 ∧ claim.seMicro = 98319 := by decide +kernel

def offsets : Nat → Int
  | 1 => 12
  | 2 => 18
  | 3 => 34
  | 4 => 36
  | 5 => 56
  | 6 => 54
  | _ => 0

theorem attained : lossAll panel 20 1 offsets = 280 ∧ baseLoss panel 20 = 280 := by
  decide +kernel

theorem optimality (p q : Int) (a : Nat → Int) :
    280 * sq q + 60 * sq (p - 20*q) ≤ lossAll panel p q a := by
  have h := scoreLowerBound panel p q 20 a exactCenter exactScore
  rw [attained.2, show 10 * (panel.length : Int) = 60 by decide +kernel] at h
  exact h

theorem uniqueSlope (p q : Int) (a : Nat → Int)
    (h : lossAll panel p q a ≤ 280 * sq q) : p = 20*q := by
  have hb := optimality p q a
  have hn : 0 ≤ sq (p - 20*q) := square_nonneg _
  have hz : (p - 20*q) * (p - 20*q) = 0 := by
    change sq (p - 20*q) = 0
    omega
  have he := Int.mul_eq_zero.mp hz
  omega

/-- In the alternative specification with time fixed effects, the entire
    regressor x(t) = t-1 can be absorbed into the period effects. -/
theorem timeShift (p delta t a tau : Int) :
    a + (p + delta) * (t - 1) + (tau - delta * (t - 1)) =
    a + p * (t - 1) + tau := by grind

theorem badCoefficient : check panel { claim with betaMicro := 2000001 } = false := by decide +kernel
theorem badLastDigit : check panel { claim with seMicro := 98320 } = false := by decide +kernel
theorem badSample : check panel { claim with n := 29 } = false := by decide +kernel
theorem badCorrection : check panel { claim with varNum := 7, varDen := 900 } = false := by decide +kernel

#print axioms accepted
#print axioms varianceWitness
#print axioms attained
#print axioms optimality
#print axioms uniqueSlope
#print axioms timeShift
end Panel
