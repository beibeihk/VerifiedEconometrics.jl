import Universal

/-! FWL certificate over arbitrary finite samples and finite lists of columns.
    d clears fitted coefficients and t clears the projection of x.
    Controls may include any number of indicators or collinear columns. -/
namespace Multiple
open Certificate

set_option maxHeartbeats 2000000
variable {ι κ : Type}

def combine (cols : List κ) (Z : κ → ι → Int) (c : κ → Int) (i : ι) : Int :=
  (cols.map (fun j => c j * Z j i)).sum

def fit (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (c : κ → Int) (b d : Int) : ι → Int :=
  residual y x (combine cols Z c) b d

def projection (cols : List κ) (x : ι → Int) (Z : κ → ι → Int)
    (a : κ → Int) (t : Int) (i : ι) : Int :=
  t * x i - combine cols Z a i

def agrees (rows : List ι) (u v : ι → Int) : Bool :=
  rows.all (fun i => u i == v i)

def orthogonal (rows : List ι) (cols : List κ) (Z : κ → ι → Int) (v : ι → Int) : Bool :=
  cols.all (fun j => dot rows v (Z j) == 0)

/-- A row-checkable primal solution r and FWL direction w. -/
def accepts (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (c a : κ → Int) (w r : ι → Int) (b d t : Int) : Bool :=
  decide (0 < d ∧ 0 < t ∧ 0 < dot rows w x ∧ dot rows r x = 0) &&
  agrees rows r (fit cols y x Z c b d) &&
  agrees rows w (projection cols x Z a t) &&
  orthogonal rows cols Z r && orthogonal rows cols Z w

theorem orthogonal_combination (rows : List ι) (cols : List κ)
    (Z : κ → ι → Int) (h : κ → Int) (v : ι → Int)
    (hv : orthogonal rows cols Z v = true) :
    dot rows v (combine cols Z h) = 0 := by
  simp only [orthogonal, List.all_eq_true, beq_iff_eq] at hv
  induction cols with
  | nil =>
    clear hv
    induction rows with
    | nil => rfl
    | cons i rows ih =>
      rw [dot_cons, ih]
      simp [combine]
  | cons j js ih =>
    have he : combine (j :: js) Z h = (fun i => h j * Z j i + combine js Z h i) := by
      funext i
      simp [combine]
    rw [he, dot_plus, dot_scale, hv j (by simp),
        ih (fun k hk => hv k (List.mem_cons_of_mem _ hk)), Int.mul_zero, Int.add_zero]

private theorem congruent (rows : List ι) (v u z : ι → Int)
    (h : agrees rows u z = true) : dot rows v u = dot rows v z := by
  simp only [agrees, List.all_eq_true, beq_iff_eq] at h
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    rw [dot_cons, dot_cons, h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem symmetric (rows : List ι) (u v : ι → Int) :
    dot rows u v = dot rows v u := by
  induction rows with
  | nil => rfl
  | cons i rows ih => rw [dot_cons, dot_cons, ih, Int.mul_comm (u i)]

private theorem linear (rows : List ι) (v y x : ι → Int) (d b : Int) :
    dot rows v (fun i => d * y i - b * x i) = d * dot rows v y - b * dot rows v x := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih => simp only [dot_cons, ih]; grind

theorem dot_fit (rows : List ι) (cols : List κ) (v y x : ι → Int) (Z : κ → ι → Int)
    (c : κ → Int) (b d : Int) (h : orthogonal rows cols Z v = true) :
    dot rows v (fit cols y x Z c b d) = d * dot rows v y - b * dot rows v x := by
  unfold fit
  rw [dot_residual, orthogonal_combination rows cols Z c v h, Int.sub_zero]

theorem dot_projection (rows : List ι) (cols : List κ) (v x : ι → Int) (Z : κ → ι → Int)
    (a : κ → Int) (t : Int) (h : orthogonal rows cols Z v = true) :
    dot rows v (projection cols x Z a t) = t * dot rows v x := by
  have hlin := linear rows v x (combine cols Z a) t 1
  simp only [Int.one_mul, orthogonal_combination rows cols Z a v h, Int.sub_zero] at hlin
  exact hlin

structure Moments (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (w r : ι → Int) (b d t : Int) : Prop where
  denominators : 0 < d ∧ 0 < t
  identified : 0 < dot rows w x
  normal : dot rows r x = 0
  nuisance_r : orthogonal rows cols Z r = true
  nuisance_w : orthogonal rows cols Z w = true
  residual : n2 rows r = d * dot rows r y
  norm : n2 rows w = t * dot rows w x
  orth : dot rows w r = 0
  fwl : d * dot rows w y = b * dot rows w x

theorem moments (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (c a : κ → Int) (w r : ι → Int) (b d t : Int)
    (h : accepts rows cols y x Z c a w r b d t = true) :
    Moments rows cols y x Z w r b d t := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, ht, hx, hn⟩, hr⟩, hw⟩, hor⟩, how⟩ := h
  have ho : dot rows w r = 0 := by
    rw [symmetric, congruent rows r _ _ hw, dot_projection rows cols r x Z a t hor,
        hn, Int.mul_zero]
  refine ⟨⟨hd, ht⟩, hx, hn, hor, how, ?_, ?_, ho, ?_⟩
  · unfold n2
    rw [congruent rows r _ _ hr, dot_fit rows cols r y x Z c b d hor, hn,
        Int.mul_zero, Int.sub_zero]
  · unfold n2
    rw [congruent rows w _ _ hw, dot_projection rows cols w x Z a t how]
  · rw [congruent rows w _ _ hr, dot_fit rows cols w y x Z c b d how] at ho
    omega

/-- For EVERY rational rival p/q with nuisance coefficients h/q,
    the increase in squared loss is itself an exact squared norm.
    Cauchy gives the accompanying quantitative identification inequality. -/
theorem gap (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (w r : ι → Int) (b d t : Int)
    (hw : Moments rows cols y x Z w r b d t) (p q : Int) (h : κ → Int) :
    let u := fit cols y x Z h p q
    let Δ := sq d * n2 rows u - sq q * n2 rows r
    Δ = n2 rows (fun i => d * u i - q * r i) ∧
    sq ((q*b-d*p) * dot rows w x) ≤ n2 rows w * Δ := by
  let u := fit cols y x Z h p q
  have he : dot rows u r = q * dot rows r y := by
    rw [symmetric, dot_fit rows cols r y x Z h p q hw.nuisance_r, hw.normal,
        Int.mul_zero, Int.sub_zero]
  have hn : sq d * n2 rows u - sq q * n2 rows r =
      n2 rows (fun i => d * u i - q * r i) := by
    rw [norm_linear, hw.residual, he]
    unfold sq
    grind
  have hu : dot rows w u = q * dot rows w y - p * dot rows w x :=
    dot_fit rows cols w y x Z h p q hw.nuisance_w
  have hm : dot rows w (fun i => d * u i - q * r i) = (q*b-d*p) * dot rows w x := by
    rw [linear, hu, hw.orth]
    have hf := hw.fwl
    grind
  have hs := cauchy rows w (fun i => d * u i - q * r i)
  rw [hm, ← hn] at hs
  exact ⟨hn, hs⟩

private theorem square_zero (x : Int) (h : sq x ≤ 0) : x = 0 := by
  by_cases he : x = 0
  · exact he
  by_cases hp : 0 < x
  · have hpos : 0 < sq x := Int.mul_pos hp hp
    omega
  have hn : 0 < -x := by omega
  have hpos := Int.mul_pos hn hn
  rw [Int.neg_mul_neg] at hpos
  unfold sq at h
  omega

def Optimal (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (r : ι → Int) (b d : Int) : Prop :=
  ∀ (p q : Int) (h : κ → Int), 0 < q →
    sq q * n2 rows r ≤ sq d * n2 rows (fit cols y x Z h p q) ∧
    (sq d * n2 rows (fit cols y x Z h p q) ≤ sq q * n2 rows r → q*b = d*p)

/-- Feasibility, global optimality, uniqueness of the target (not the
    nuisance coefficients), and the exact FWL coefficient identity. -/
theorem sound (rows : List ι) (cols : List κ) (y x : ι → Int) (Z : κ → ι → Int)
    (c a : κ → Int) (w r : ι → Int) (b d t : Int)
    (ok : accepts rows cols y x Z c a w r b d t = true) :
    agrees rows r (fit cols y x Z c b d) = true ∧
    Moments rows cols y x Z w r b d t ∧ Optimal rows cols y x Z r b d := by
  have hw := moments rows cols y x Z c a w r b d t ok
  have hr : agrees rows r (fit cols y x Z c b d) = true := by
    simp only [accepts, Bool.and_eq_true] at ok
    exact ok.1.1.1.2
  refine ⟨hr, hw, ?_⟩
  intro p q h _
  obtain ⟨hn, hs⟩ := gap rows cols y x Z w r b d t hw p q h
  have ha := n2_nonneg rows (fun i => d * fit cols y x Z h p q i - q * r i)
  have hl : sq q * n2 rows r ≤ sq d * n2 rows (fit cols y x Z h p q) := by omega
  refine ⟨hl, ?_⟩
  intro hle
  rw [Int.le_antisymm hle hl, Int.sub_self, Int.mul_zero] at hs
  have hz := square_zero _ hs
  have he := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hw.identified)
    (show (q*b-d*p) * dot rows w x = 0 * dot rows w x by rw [Int.zero_mul]; exact hz)
  omega

/-- Any normal-equation solution for a second response Y has target
    coefficient (w'Y)/(w'x), using the same projected direction w. -/
theorem response (rows : List ι) (cols : List κ) (Y x : ι → Int) (Z : κ → ι → Int)
    (a : κ → Int) (w : ι → Int) (t p q : Int) (h : κ → Int)
    (hw : agrees rows w (projection cols x Z a t) = true)
    (how : orthogonal rows cols Z w = true)
    (hx : dot rows (fit cols Y x Z h p q) x = 0)
    (hu : orthogonal rows cols Z (fit cols Y x Z h p q) = true) :
    q * dot rows w Y = p * dot rows w x := by
  have he : dot rows w (fit cols Y x Z h p q) = 0 := by
    rw [symmetric, congruent rows _ _ _ hw, dot_projection rows cols _ x Z a t hu,
        hx, Int.mul_zero]
  rw [dot_fit rows cols w Y x Z h p q how] at he
  omega

variable {γ : Type} [DecidableEq γ]

/-- The normal equations for response 1{g=j} r/d, with target p/q
    and nuisance h/(d*q), imply the entire cluster influence identity.
    Its right side is exactly the numerator used in Cluster.score. -/
theorem groupScore (rows : List ι) (cols : List κ) (x : ι → Int) (Z : κ → ι → Int)
    (a : κ → Int) (w r : ι → Int) (t d : Int) (g : ι → γ) (j : γ)
    (p q : Int) (h : κ → Int)
    (hw : agrees rows w (projection cols x Z a t) = true)
    (how : orthogonal rows cols Z w = true)
    (hx : dot rows (fit cols (fun i => indicator g j i * r i) x Z h (d*p) q) x = 0)
    (hu : orthogonal rows cols Z (fit cols (fun i => indicator g j i * r i) x Z h (d*p) q) = true) :
    d * dot rows w x * p = q * dot rows (indicator g j) (fun i => w i * r i) := by
  have he := response rows cols (fun i => indicator g j i * r i) x Z a w t (d*p) q h
    hw how hx hu
  have perm (is : List ι) :
      dot is w (fun i => indicator g j i * r i) =
      dot is (indicator g j) (fun i => w i * r i) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [dot_cons, dot_cons, ih]
      grind
  rw [perm] at he
  grind

#print axioms orthogonal_combination
#print axioms moments
#print axioms gap
#print axioms sound
#print axioms response
#print axioms groupScore
end Multiple
