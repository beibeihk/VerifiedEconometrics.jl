import Init

/-! Kernel proof for a sublevel-set certificate in least squares.
    The rows need not be rectangular, sorted or unique. One index type per
    sample keeps coordinates aligned, with multiplicity given by the list.
    All arithmetic is exact. This module uses no external solver. -/
namespace Certificate

set_option maxHeartbeats 2000000
variable {ι : Type}

def sq (a : Int) := a * a

def dot (rows : List ι) (a b : ι → Int) : Int :=
  (rows.map (fun i => a i * b i)).sum

def n2 (rows : List ι) (a : ι → Int) := dot rows a a

def residual (y x z : ι → Int) (b q : Int) (i : ι) :=
  q * y i - b * x i - z i

def shift (r u : ι → Int) (q : Int) (i : ι) :=
  r i - q * u i

theorem sq_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have g : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg g g

theorem dot_cons (i : ι) (rows : List ι) (a b : ι → Int) :
    dot (i :: rows) a b = a i * b i + dot rows a b := by
  simp [dot]

theorem n2_nonneg (rows : List ι) (a : ι → Int) : 0 ≤ n2 rows a := by
  unfold n2
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    rw [dot_cons]
    exact Int.add_nonneg (sq_nonneg _) ih

theorem dot_residual (rows : List ι) (v y x z : ι → Int) (b q : Int) :
    dot rows v (residual y x z b q) =
      q * dot rows v y - b * dot rows v x - dot rows v z := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih, residual]
    grind

theorem dot_shift (rows : List ι) (v r u : ι → Int) (q : Int) :
    dot rows v (shift r u q) = dot rows v r - q * dot rows v u := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih, shift]
    grind

theorem norm_linear (rows : List ι) (v w : ι → Int) (s t : Int) :
    n2 rows (fun i => s * v i - t * w i) =
    sq s * n2 rows v + sq t * n2 rows w - 2*s*t*dot rows v w := by
  unfold n2 sq
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih]
    grind

/-- Finite integer Cauchy–Schwarz by the Lagrange sum-of-squares recurrence. -/
theorem cauchy (rows : List ι) (v w : ι → Int) :
    sq (dot rows v w) ≤ n2 rows v * n2 rows w := by
  induction rows with
  | nil => simp [dot, n2, sq]
  | cons i rows ih =>
    have recStep :
        n2 (i :: rows) v * n2 (i :: rows) w - sq (dot (i :: rows) v w) =
        n2 rows v * n2 rows w - sq (dot rows v w) +
        n2 rows (fun j => w i * v j - v i * w j) := by
      rw [norm_linear rows v w (w i) (v i)]
      simp only [n2, dot_cons, sq]
      grind
    have hn := n2_nonneg rows (fun j => w i * v j - v i * w j)
    omega

theorem shift_norm (rows : List ι) (r u : ι → Int) (q : Int) :
    n2 rows (shift r u q) =
      n2 rows r + sq q * n2 rows u - 2*q*dot rows u r := by
  unfold n2 sq
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih, shift]
    grind

/-- Translation by a common dual vector preserves every comparison of SSEs. -/
theorem sublevel (rows : List ι) (y x u z₀ z : ι → Int) (b₀ b q : Int)
    (hx : dot rows u x = 0) (h₀ : dot rows u z₀ = 0) (hz : dot rows u z = 0)
    (hle : n2 rows (residual y x z b q) ≤
           sq q * n2 rows (residual y x z₀ b₀ 1)) :
    n2 rows (shift (residual y x z b q) u q) ≤
      sq q * n2 rows (shift (residual y x z₀ b₀ 1) u 1) := by
  rw [shift_norm, shift_norm, dot_residual, dot_residual, hx, h₀, hz]
  have h := show
      sq q * (n2 rows (residual y x z₀ b₀ 1) + sq 1 * n2 rows u -
      2*1*(1 * dot rows u y - b₀ * 0 - 0)) =
      sq q * n2 rows (residual y x z₀ b₀ 1) + sq q * n2 rows u -
      2*q*(q * dot rows u y - b * 0 - 0) by unfold sq; grind
  rw [h]
  omega

/-- Any rival with SSE no larger than the candidate has its coefficient inside
    this enclosure. The rival is (b/q,z/q). The nuisance fit z may contain
    arbitrarily many fixed effects and controls. No optimality premise is used.
    The bound itself does not need a positive denominator or nonzero w'x;
    the rounding theorem below enforces both. -/
theorem enclosure (rows : List ι) (y x w u z₀ z : ι → Int) (b₀ b q : Int)
    (hx : dot rows u x = 0) (h₀ : dot rows u z₀ = 0) (hz : dot rows u z = 0)
    (hw : dot rows w z = 0)
    (hle : n2 rows (residual y x z b q) ≤
           sq q * n2 rows (residual y x z₀ b₀ 1)) :
    sq (q * dot rows w (shift y u 1) - b * dot rows w x) ≤
      sq q * (n2 rows w * n2 rows (shift (residual y x z₀ b₀ 1) u 1)) := by
  have hc := cauchy rows w (shift (residual y x z b q) u q)
  have ht := sublevel rows y x u z₀ z b₀ b q hx h₀ hz hle
  have hmul := Int.mul_le_mul_of_nonneg_left ht (n2_nonneg rows w)
  rw [show n2 rows w * (sq q * n2 rows (shift (residual y x z₀ b₀ 1) u 1)) =
        sq q * (n2 rows w * n2 rows (shift (residual y x z₀ b₀ 1) u 1)) by grind] at hmul
  have hdot : dot rows w (shift (residual y x z b q) u q) =
      q * dot rows w (shift y u 1) - b * dot rows w x := by
    rw [dot_shift, dot_residual, hw, dot_shift]
    grind
  rw [hdot] at hc
  exact Int.le_trans hc hmul

#print axioms cauchy
#print axioms enclosure

/-- The entire interval around t/s with squared half-width K/s² must fit
    strictly between L/D and H/D. No arbitrary tie breaking at cell boundaries. -/
def inside (t s K L H D : Int) : Prop :=
  0 < s ∧ 0 < D ∧ L*s < D*t ∧ D*t < H*s ∧
  sq D * K < sq (D*t-L*s) ∧ sq D * K < sq (H*s-D*t)

private theorem scaledDistance (q d a r K : Int)
    (hq : 0 < q) (hr : 0 < r)
    (ht : sq a ≤ sq q * K) (hf : sq d * K < sq r) :
    -(q * r) < d * a ∧ d * a < q * r := by
  have h₁ := Int.mul_le_mul_of_nonneg_left ht (sq_nonneg d)
  have h₂ := Int.mul_lt_mul_of_pos_left hf (Int.mul_pos hq hq)
  have h₃ : sq (d*a) < sq (q*r) := by
    have id₁ : sq d * sq a = sq (d*a) := by unfold sq; grind
    have id₂ : sq d * (sq q * K) = q*q * (sq d * K) := by unfold sq; grind
    have id₃ : q*q * sq r = sq (q*r) := by unfold sq; grind
    rw [id₁, id₂] at h₁
    rw [id₃] at h₂
    exact Int.lt_of_le_of_lt h₁ h₂
  have hp := Int.mul_pos hq hr
  apply Classical.byContradiction
  intro hnot
  have hpos : (q*r ≤ d*a) ∨ (d*a ≤ -(q*r)) := by omega
  rcases hpos with hi | lo
  · have h := Int.mul_nonneg (show 0 ≤ d*a-q*r by omega)
        (show 0 ≤ d*a+q*r by omega)
    have hi' : (d*a-q*r)*(d*a+q*r) = sq (d*a) - sq (q*r) := by unfold sq; grind
    omega
  · have h := Int.mul_nonneg (show 0 ≤ -(d*a)-q*r by omega)
        (show 0 ≤ -(d*a)+q*r by omega)
    have lo' : (-(d*a)-q*r)*(-(d*a)+q*r) = sq (d*a) - sq (q*r) := by unfold sq; grind
    omega

theorem interval (t s K L H D b q : Int) (hq : 0 < q)
    (h : inside t s K L H D)
    (hbound : sq (q*t-b*s) ≤ sq q * K) :
    L*q < D*b ∧ D*b < H*q := by
  obtain ⟨hs, _, h₁, h₂, h₃, h₄⟩ := h
  have hlo := (scaledDistance q D (q*t-b*s) (D*t-L*s) K hq (by omega) hbound h₃).2
  have hhi := (scaledDistance q D (q*t-b*s) (H*s-D*t) K hq (by omega) hbound h₄).1
  constructor
  · have hid : (D*b - L*q)*s = q*(D*t-L*s) - D*(q*t-b*s) := by grind
    apply Classical.byContradiction
    intro hbad
    have hmul := Int.mul_nonneg (show 0 ≤ L*q-D*b by omega) (show 0 ≤ s by omega)
    have he : (L*q-D*b)*s = -((D*b-L*q)*s) := by grind
    omega
  · have hid : (H*q - D*b)*s = q*(H*s-D*t) + D*(q*t-b*s) := by grind
    apply Classical.byContradiction
    intro hbad
    have hmul := Int.mul_nonneg (show 0 ≤ D*b-H*q by omega) (show 0 ≤ s by omega)
    have he : (D*b-H*q)*s = -((H*q-D*b)*s) := by grind
    omega

/-- If s = w'x > 0 and the proposed enclosure is strictly inside a rounding
    cell, no fit as good as the candidate can have a slope outside that cell.
    m is the printed integer, base the number of ticks in one reported unit.
    v positive input slope units correspond to one reported unit. -/
theorem rounding (rows : List ι) (y x w u z₀ z : ι → Int) (b₀ b q m base v : Int)
    (hq : 0 < q) (hx : dot rows u x = 0)
    (h₀ : dot rows u z₀ = 0) (hz : dot rows u z = 0) (hw : dot rows w z = 0)
    (hle : n2 rows (residual y x z b q) ≤ sq q * n2 rows (residual y x z₀ b₀ 1))
    (h : inside (dot rows w (shift y u 1)) (dot rows w x)
                (n2 rows w * n2 rows (shift (residual y x z₀ b₀ 1) u 1))
                ((2*m-1)*v) ((2*m+1)*v) (2*base)) :
    (2*m-1)*v*q < 2*base*b ∧ 2*base*b < (2*m+1)*v*q := by
  exact interval _ _ _ _ _ _ b q hq h (enclosure rows y x w u z₀ z b₀ b q hx h₀ hz hw hle)

#print axioms interval
#print axioms rounding

/-! Transporting group balance to orthogonality.
    Checking a finite sum for each observed level implies that each
    additive fixed effect drops out, regardless of graph connectivity. -/
variable {G H : Type} [DecidableEq G] [DecidableEq H]

def indicator (g : ι → G) (j : G) (i : ι) : Int :=
  if g i = j then 1 else 0

def balanced (rows : List ι) (g : ι → G) (w : ι → Int) : Bool :=
  (rows.map g).all fun j => dot rows w (indicator g j) == 0

theorem dot_plus (rows : List ι) (w a b : ι → Int) :
    dot rows w (fun i => a i + b i) = dot rows w a + dot rows w b := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih]
    grind

theorem dot_scale (rows : List ι) (w a : ι → Int) (c : Int) :
    dot rows w (fun i => c * a i) = c * dot rows w a := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih]
    grind

private theorem dot_eq_on (rows : List ι) (w a b : ι → Int)
    (h : ∀ i ∈ rows, a i = b i) : dot rows w a = dot rows w b := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    rw [dot_cons, dot_cons, h i (by simp), ih (by intros; apply h; simp_all)]

private theorem dot_zero (rows : List ι) (w : ι → Int) :
    dot rows w (fun _ => 0) = 0 := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih => rw [dot_cons, Int.mul_zero, Int.zero_add, ih]

theorem groupOrthogonal (rows : List ι) (g : ι → G) (w : ι → Int)
    (effect : G → Int) (h : balanced rows g w = true) :
    dot rows w (fun i => effect (g i)) = 0 := by
  simp only [balanced, List.all_eq_true, beq_iff_eq] at h
  have aux : ∀ levels : List G, (∀ j ∈ levels, dot rows w (indicator g j) = 0) →
      dot rows w (fun i => if g i ∈ levels then effect (g i) else 0) = 0 := by
    intro levels
    induction levels with
    | nil =>
      intro _
      simpa using dot_zero rows w
    | cons j levels ih =>
      intro hlev
      have step := ih (by intro k hk; exact hlev k (List.mem_cons_of_mem _ hk))
      by_cases hj : j ∈ levels
      · have eq : (fun i => if g i ∈ j :: levels then effect (g i) else 0) =
                    (fun i => if g i ∈ levels then effect (g i) else 0) := by
          funext i
          by_cases e : g i = j <;> simp [e, hj]
        rw [eq, step]
      · have eq : (fun i => if g i ∈ j :: levels then effect (g i) else 0) =
                    (fun i => effect j * indicator g j i +
                            (if g i ∈ levels then effect (g i) else 0)) := by
          funext i
          by_cases e : g i = j <;> simp [e, indicator, hj]
        rw [eq, dot_plus rows w (fun i => effect j * indicator g j i)
                         (fun i => if g i ∈ levels then effect (g i) else 0),
            dot_scale rows w (indicator g j), step, hlev j (by simp)]
        simp
  have e : ∀ i ∈ rows, effect (g i) = if g i ∈ rows.map g then effect (g i) else 0 := by
    intro i hi
    exact (if_pos (List.mem_map_of_mem hi)).symm
  exact (dot_eq_on rows w _ _ e).trans (aux (rows.map g) h)

def nuisance (g : ι → G) (h : ι → H) (a : G → Int) (d : H → Int) (i : ι) :=
  a (g i) + d (h i)

theorem twoWayOrthogonal (rows : List ι) (g : ι → G) (h : ι → H) (w : ι → Int)
    (a : G → Int) (d : H → Int)
    (hg : balanced rows g w = true) (hh : balanced rows h w = true) :
    dot rows w (nuisance g h a d) = 0 := by
  unfold nuisance
  rw [dot_plus rows w (fun i => a (g i)) (fun i => d (h i)),
      groupOrthogonal rows g w a hg, groupOrthogonal rows h w d hh, Int.add_zero]

/-- Certificate independent of rival slope and nuisance coefficients.
    Once these tests hold, every rational fit at least as good as the incumbent
    provably rounds inside the same cell, even on disconnected designs. -/
theorem twoWayRounding (rows : List ι) (g : ι → G) (h : ι → H)
    (y x w u : ι → Int) (a₀ : G → Int) (d₀ : H → Int) (b₀ m base v : Int)
    (huX : dot rows u x = 0)
    (huG : balanced rows g u = true) (huH : balanced rows h u = true)
    (hwG : balanced rows g w = true) (hwH : balanced rows h w = true)
    (gate : inside (dot rows w (shift y u 1)) (dot rows w x)
      (n2 rows w * n2 rows (shift (residual y x (nuisance g h a₀ d₀) b₀ 1) u 1))
      ((2*m-1)*v) ((2*m+1)*v) (2*base)) :
    ∀ (b q : Int) (a : G → Int) (d : H → Int), 0 < q →
    n2 rows (residual y x (nuisance g h a d) b q) ≤
    sq q * n2 rows (residual y x (nuisance g h a₀ d₀) b₀ 1) →
    (2*m-1)*v*q < 2*base*b ∧ 2*base*b < (2*m+1)*v*q := by
  intro b q a d hq hle
  exact rounding rows y x w u _ _ b₀ b q m base v hq huX
    (twoWayOrthogonal rows g h u a₀ d₀ huG huH)
    (twoWayOrthogonal rows g h u a d huG huH)
    (twoWayOrthogonal rows g h w a d hwG hwH)
    hle gate

#print axioms twoWayRounding

instance decInside (t s K L H D : Int) : Decidable (inside t s K L H D) := by
  unfold inside
  infer_instance

/-- A finite, specification-level oracle. The grouped sums here are intentionally
    transparent and quadratic; Julia can aggregate them in one pass. -/
def accepts (rows : List ι) (g : ι → G) (h : ι → H)
    (y x w u : ι → Int) (a₀ : G → Int) (d₀ : H → Int) (b₀ m base v : Int) : Bool :=
  decide (0 < v) && decide (0 < base) && (dot rows u x == 0) &&
  balanced rows g u && balanced rows h u &&
  balanced rows g w && balanced rows h w &&
  decide (inside (dot rows w (shift y u 1)) (dot rows w x)
    (n2 rows w * n2 rows (shift (residual y x (nuisance g h a₀ d₀) b₀ 1) u 1))
    ((2*m-1)*v) ((2*m+1)*v) (2*base))

theorem sound (rows : List ι) (g : ι → G) (h : ι → H)
    (y x w u : ι → Int) (a₀ : G → Int) (d₀ : H → Int) (b₀ m base v : Int)
    (ok : accepts rows g h y x w u a₀ d₀ b₀ m base v = true) :
    ∀ (b q : Int) (a : G → Int) (d : H → Int), 0 < q →
    n2 rows (residual y x (nuisance g h a d) b q) ≤
    sq q * n2 rows (residual y x (nuisance g h a₀ d₀) b₀ 1) →
    (2*m-1)*v*q < 2*base*b ∧ 2*base*b < (2*m+1)*v*q := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hx⟩, huG⟩, huH⟩, hwG⟩, hwH⟩, gate⟩ := ok
  exact twoWayRounding rows g h y x w u a₀ d₀ b₀ m base v hx huG huH hwG hwH gate

#print axioms sound

namespace Eight

structure Cell where
  firm : Nat
  time : Nat
  y : Int
  x : Int
  w : Int
  u : Int

open Cell

def sample : List Cell := [
  ⟨1,1,82500,1, 1,     0⟩, ⟨1,2,90000,0,-1, 10000⟩, ⟨1,3, 80000,0,0,-10000⟩,
  ⟨2,1,80000,0,-1,     0⟩, ⟨2,2,80000,0, 1,-10000⟩, ⟨2,3,110000,0,0, 10000⟩,
  ⟨3,1,90000,0, 0,     0⟩, ⟨3,2,100000,0,0,     0⟩]

def firmFit (i : Nat) : Int := 20000 + 10000*i
def timeFit (i : Nat) : Int := 30000 + 10000*i

def passes (b₀ m base : Int) :=
  accepts sample firm time y x w u firmFit timeFit b₀ m base 10000

theorem three : passes 12499 1250 1000 = true := by decide +kernel
theorem notFour : passes 12499 12500 10000 = false := by decide +kernel
theorem refined : passes 12500 12500 10000 = true := by decide +kernel

theorem wrongWitness :
    accepts sample firm time y x x u firmFit timeFit 12499 1250 1000 10000 =
    false := by decide +kernel

/-- Quantifies over all better or equally good rational fits, with no
    stationarity hypothesis. Three printed places are certified. -/
theorem allThree :
    ∀ (b q : Int) (a d : Nat → Int), 0 < q →
    n2 sample (residual y x (nuisance firm time a d) b q) ≤
    sq q * n2 sample (residual y x (nuisance firm time firmFit timeFit) 12499 1) →
    12495*q < b ∧ b < 12505*q := by
  intro b q a d hq hle
  have hv := sound sample firm time y x w u firmFit timeFit 12499 1250 1000 10000
    three b q a d hq hle
  omega

#print axioms three
#print axioms notFour
#print axioms refined
#print axioms wrongWitness
#print axioms allThree

end Eight

end Certificate
