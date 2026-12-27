import Universal

/-! One-way CR1 from exact FWL scores. The square root is specified by
    rational cuts, so no representability of the SE in ℚ is assumed. -/
namespace Cluster
open Certificate

set_option maxHeartbeats 2000000

def numerator (N G Q : Int) := G * (N-1) * Q
def denominator (N G k A : Int) := (G-1) * (N-k) * sq A

def betaAccepts (b d m base : Int) : Bool :=
  decide (0 < d ∧ 0 < base ∧ (2*m-1)*d < 2*base*b ∧ 2*base*b < (2*m+1)*d)

theorem betaSound (b d m base : Int) (h : betaAccepts b d m base = true) :
    0 < d ∧ 0 < base ∧ (2*m-1)*d < 2*base*b ∧ 2*base*b < (2*m+1)*d := by
  simpa only [betaAccepts, decide_eq_true_eq] using h

/-- m=0 has a negative lower endpoint: squaring it would reverse the test. -/
def accepts (N G k A Q m base : Int) : Bool :=
  decide (1 < G ∧ G ≤ N ∧ 0 < k ∧ k < N ∧ 0 < A ∧ 0 ≤ Q ∧ 0 ≤ m ∧ 0 < base ∧
    (m = 0 ∨ sq (2*m-1) * denominator N G k A < sq (2*base) * numerator N G Q) ∧
    sq (2*base) * numerator N G Q < sq (2*m+1) * denominator N G k A)

/-- A comparison against every rational probe, including when the
    nonnegative square root is irrational. Each implication stands alone. -/
def cuts (U D m base : Int) : Prop :=
  ∀ u v : Int, 0 ≤ u → 0 < v →
    (sq v * U ≤ sq u * D → (2*m-1)*v < 2*base*u) ∧
    (sq u * D ≤ sq v * U → 2*base*u < (2*m+1)*v)

structure Certified (N G k A Q m base : Int) : Prop where
  groups : 1 < G ∧ G ≤ N
  rank : 0 < k ∧ k < N
  scale : 0 < A
  meat : 0 ≤ Q
  nonneg : 0 ≤ numerator N G Q
  positive : 0 < denominator N G k A
  display : 0 ≤ m ∧ 0 < base
  lower : m = 0 ∨ sq (2*m-1) * denominator N G k A < sq (2*base) * numerator N G Q
  upper : sq (2*base) * numerator N G Q < sq (2*m+1) * denominator N G k A
  rounding : cuts (numerator N G Q) (denominator N G k A) m base

private theorem fromSquares (x y D : Int) (hD : 0 < D) (hx : 0 ≤ x)
    (h : sq x * D < sq y * D) (hy : 0 ≤ y) : x < y := by
  have hsq := Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hD)
  by_cases hh : x < y
  · exact hh
  have hyx : y ≤ x := by omega
  have hrev : sq y ≤ sq x := Int.mul_le_mul hyx hyx hy hx
  omega

theorem rounding (U D m base : Int) (hD : 0 < D) (hm : 0 ≤ m) (hb : 0 < base)
    (h1 : m = 0 ∨ sq (2*m-1) * D < sq (2*base) * U)
    (h2 : sq (2*base) * U < sq (2*m+1) * D) : cuts U D m base := by
  intro u v hu hv
  have hp : 0 < sq v := Int.mul_pos hv hv
  have hb' : 0 ≤ 2*base*u := Int.mul_nonneg (by omega) hu
  have mulsq (x y : Int) : sq x * (sq y * D) = sq (x*y) * D := by unfold sq; grind
  have swap (x y : Int) : sq y * (sq x * U) = sq x * (sq y * U) := by grind
  constructor
  · intro h
    rcases h1 with h0 | h0
    · rw [h0]; omega
    · by_cases he : m = 0
      · rw [he]; omega
      have lo := Int.mul_lt_mul_of_pos_left h0 hp
      rw [swap] at lo
      have hi := Int.mul_le_mul_of_nonneg_left h (sq_nonneg (2*base))
      have hh := Int.lt_of_lt_of_le lo hi
      rw [mulsq, mulsq, Int.mul_comm v] at hh
      exact fromSquares _ _ D hD (Int.mul_nonneg (by omega) (by omega)) hh hb'
  · intro h
    have lo := Int.mul_le_mul_of_nonneg_left h (sq_nonneg (2*base))
    have hi := Int.mul_lt_mul_of_pos_left h2 hp
    rw [swap] at hi
    have hh := Int.lt_of_le_of_lt lo hi
    rw [mulsq, mulsq, Int.mul_comm v] at hh
    exact fromSquares _ _ D hD hb' hh (Int.mul_nonneg (by omega) (by omega))

theorem valid (N G k A Q : Int) (hG : 1 < G) (hN : G ≤ N)
    (hk : k < N) (hA : 0 < A) (hQ : 0 ≤ Q) :
    0 ≤ numerator N G Q ∧ 0 < denominator N G k A := by
  constructor
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hQ
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos hA hA)

theorem sound (N G k A Q m base : Int) (h : accepts N G k A Q m base = true) :
    Certified N G k A Q m base := by
  simp only [accepts, decide_eq_true_eq] at h
  obtain ⟨hG, hN, hk, hr, hA, hQ, hm, hb, h1, h2⟩ := h
  obtain ⟨hn, hd⟩ := valid N G k A Q hG hN hr hA hQ
  exact ⟨⟨hG, hN⟩, ⟨hk, hr⟩, hA, hQ, hn, hd, ⟨hm, hb⟩, h1, h2,
         rounding _ _ _ _ hd hm hb h1 h2⟩

variable {ι γ : Type} [DecidableEq γ]

/-- Each observed label once. The list of rows may contain repetitions. -/
def groups (g : ι → γ) : List ι → List γ
  | [] => []
  | i :: is =>
    let gs := groups g is
    if g i ∈ gs then gs else g i :: gs

theorem membership (rows : List ι) (g : ι → γ) (j : γ) :
    j ∈ groups g rows ↔ ∃ i ∈ rows, g i = j := by
  induction rows with
  | nil => simp [groups]
  | cons i rows ih =>
    simp only [groups]
    split
    · rename_i h
      rw [ih]
      by_cases he : g i = j
      · rw [he, ih] at h
        exact ⟨fun ⟨k, hk, hm⟩ => ⟨k, List.mem_cons_of_mem _ hk, hm⟩, fun _ => h⟩
      · simp [he]
    · rw [List.mem_cons, ih]
      constructor
      · rintro (h | ⟨k, hk, he⟩)
        · exact ⟨i, by simp, h.symm⟩
        · exact ⟨k, List.mem_cons_of_mem _ hk, he⟩
      · rintro ⟨k, hk, he⟩
        rcases List.mem_cons.mp hk with h | h
        · subst k; exact Or.inl he.symm
        · exact Or.inr ⟨k, h, he⟩

theorem distinct (rows : List ι) (g : ι → γ) : (groups g rows).Nodup := by
  induction rows with
  | nil => simp [groups]
  | cons i rows ih =>
    simp only [groups]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

theorem count (rows : List ι) (g : ι → γ) : (groups g rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [groups]
  | cons i rows ih =>
    simp only [groups, List.length_cons]
    split
    · omega
    · rw [List.length_cons]; omega

def score (rows : List ι) (g : ι → γ) (w r : ι → Int) (j : γ) : Int :=
  dot rows (indicator g j) (fun i => w i * r i)

def meat (rows : List ι) (g : ι → γ) (w r : ι → Int) : Int :=
  n2 (groups g rows) (score rows g w r)

private theorem add_score (rows : List ι) (i : ι) (g : ι → γ) (w r : ι → Int)
    (gs : List γ) (hd : gs.Nodup) :
    (gs.map (score (i :: rows) g w r)).sum =
    (gs.map (score rows g w r)).sum + (if g i ∈ gs then w i * r i else 0) := by
  induction gs with
  | nil => simp
  | cons j gs ih =>
    obtain ⟨hj, hgs⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, List.sum_cons, ih hgs]
    by_cases he : g i = j
    · simp [score, dot_cons, indicator, he, hj]
      <;> omega
    · simp [score, dot_cons, indicator, he]
      <;> omega

private theorem total_aux (rows : List ι) (g : ι → γ) (w r : ι → Int)
    (gs : List γ) (hd : gs.Nodup) (hc : ∀ i ∈ rows, g i ∈ gs) :
    (gs.map (score rows g w r)).sum = dot rows w r := by
  induction rows with
  | nil =>
    clear hc hd
    induction gs with
    | nil => rfl
    | cons j gs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp [score, dot]
  | cons i rows ih =>
    rw [add_score rows i g w r gs hd, if_pos (hc i (by simp)),
        ih (fun j h => hc j (List.mem_cons_of_mem _ h)), dot_cons, Int.add_comm]

theorem total (rows : List ι) (g : ι → γ) (w r : ι → Int) :
    ((groups g rows).map (score rows g w r)).sum = dot rows w r :=
  total_aux rows g w r (groups g rows) (distinct rows g)
    (fun i h => (membership rows g (g i)).mpr ⟨i, h, rfl⟩)

theorem meat_nonneg (rows : List ι) (g : ι → γ) (w r : ι → Int) :
    0 ≤ meat rows g w r := n2_nonneg _ _

def bread (rows : List ι) (x w : ι → Int) (d : Int) := d * dot rows w x

theorem variance (rows : List ι) (g : ι → γ) (x w r : ι → Int) (d k : Int)
    (hd : 0 < d) (hx : 0 < dot rows w x)
    (hG : 1 < ((groups g rows).length : Int)) (hk : k < (rows.length : Int)) :
    0 ≤ numerator rows.length (groups g rows).length (meat rows g w r) ∧
    0 < denominator rows.length (groups g rows).length k (bread rows x w d) :=
  valid _ _ _ _ _ hG (by have h := count rows g; omega) hk (Int.mul_pos hd hx)
    (meat_nonneg rows g w r)

def rowsAccept (rows : List ι) (g : ι → γ) (x w r : ι → Int) (d k m base : Int) : Bool :=
  accepts rows.length (groups g rows).length k (bread rows x w d) (meat rows g w r) m base

theorem rowsSound (rows : List ι) (g : ι → γ) (x w r : ι → Int) (d k m base : Int)
    (h : rowsAccept rows g x w r d k m base = true) :
    Certified rows.length (groups g rows).length k (bread rows x w d) (meat rows g w r) m base :=
  sound _ _ _ _ _ _ _ h

/-- Exact equivalence to any independently supplied group influences s_j/B.
    Each cross-product identity uses the whole cluster score, before squaring. -/
theorem equivalent (rows : List ι) (g : ι → γ) (x w r : ι → Int)
    (d k B : Int) (s : γ → Int)
    (h : ∀ j ∈ groups g rows, bread rows x w d * s j = B * score rows g w r j) :
    numerator rows.length (groups g rows).length (n2 (groups g rows) s) *
      denominator rows.length (groups g rows).length k (bread rows x w d) =
    numerator rows.length (groups g rows).length (meat rows g w r) *
      denominator rows.length (groups g rows).length k B := by
  have aux (gs : List γ)
      (hs : ∀ j ∈ gs, bread rows x w d * s j = B * score rows g w r j) :
      sq (bread rows x w d) * n2 gs s = sq B * n2 gs (score rows g w r) := by
    induction gs with
    | nil => simp [dot, n2]
    | cons j gs ih =>
      have hh : sq (bread rows x w d * s j) = sq (B * score rows g w r j) :=
        congrArg sq (hs j (by simp))
      have hi := ih (fun i hm => hs i (List.mem_cons_of_mem _ hm))
      unfold sq n2 at hi ⊢
      unfold sq at hh
      rw [dot_cons, dot_cons]
      grind
  have ha := aux (groups g rows) h
  unfold numerator denominator meat
  grind

#print axioms betaSound
#print axioms rounding
#print axioms sound
#print axioms membership
#print axioms distinct
#print axioms count
#print axioms total
#print axioms variance
#print axioms equivalent
#print axioms rowsSound
end Cluster
