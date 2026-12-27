import Init

/-!
Integer contract for one event-study contrast and a size-weighted average.
All units in the supplied two-period sample are retained for validation.
The time stamps and the meaning of the outcome columns are external input.
-/
namespace EventKernel

structure Pair where
  id : Int
  cohort : Int
  baseY : Int
  nowY : Int

def treated (rows : List Pair) (g : Int) : List Pair :=
  rows.filter (fun p => decide (p.cohort = g))

def controls (rows : List Pair) (g t base : Int) (later : Bool) : List Pair :=
  rows.filter (fun p => decide (p.cohort ≠ g ∧
    (p.cohort = 0 ∨ (later = true ∧ 0 < p.cohort ∧ max t base < p.cohort))))

def changeSum (rows : List Pair) : Int :=
  (rows.map (fun p => p.nowY - p.baseY)).sum

/-- Preconditions are checked on all supplied rows, including excluded units. -/
def requires (rows : List Pair) (g t base : Int) : Bool :=
  decide (0 < g ∧ 0 < t ∧ 0 < base ∧ base = g-1 ∧ t ≠ base ∧ (rows.map Pair.id).Nodup)
    && rows.all (fun p => decide (0 ≤ p.cohort))

def accepts (rows : List Pair) (g t base : Int) (later : Bool)
    (nt nc a b num den : Int) : Bool :=
  let tr := treated rows g
  let co := controls rows g t base later
  requires rows g t base &&
    decide (0 < nt ∧ 0 < nc ∧ 0 < den ∧
      nt = (tr.length : Int) ∧ nc = (co.length : Int) ∧
      a = changeSum tr ∧ b = changeSum co ∧
      num * (nt * nc) = den * (a * nc - b * nt))

structure Requires (rows : List Pair) (g t base : Int) : Prop where
  periods : 0 < g ∧ 0 < t ∧ 0 < base
  reference : base = g-1 ∧ t ≠ base
  unique : (rows.map Pair.id).Nodup
  labels : ∀ p ∈ rows, 0 ≤ p.cohort

theorem requiresSpec (rows : List Pair) (g t base : Int) :
    requires rows g t base = true ↔ Requires rows g t base := by
  simp only [requires, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hg, ht, hb, hr, hn, hu⟩, hl⟩
    exact ⟨⟨hg, ht, hb⟩, ⟨hr, hn⟩, hu, hl⟩
  · rintro ⟨⟨hg, ht, hb⟩, ⟨hr, hn⟩, hu, hl⟩
    exact ⟨⟨hg, ht, hb, hr, hn, hu⟩, hl⟩

theorem treatedSpec (rows : List Pair) (g : Int) (p : Pair) :
    p ∈ treated rows g ↔ p ∈ rows ∧ p.cohort = g := by
  simp [treated]

theorem controlSpec (rows : List Pair) (g t base : Int) (later : Bool) (p : Pair) :
    p ∈ controls rows g t base later ↔ p ∈ rows ∧ p.cohort ≠ g ∧
    (p.cohort = 0 ∨ (later = true ∧ 0 < p.cohort ∧ t < p.cohort ∧ base < p.cohort)) := by
  simp only [controls, List.mem_filter, decide_eq_true_eq]
  have h : max t base < p.cohort ↔ t < p.cohort ∧ base < p.cohort := by omega
  rw [h]

theorem untreated (rows : List Pair) (g t base : Int) (later : Bool)
    (p : Pair) (h : p ∈ controls rows g t base later) :
    p.cohort ≠ g ∧ (p.cohort = 0 ∨ (t < p.cohort ∧ base < p.cohort)) := by
  obtain ⟨_, he, hc⟩ := (controlSpec rows g t base later p).mp h
  exact ⟨he, hc.imp_right (fun hr => hr.2.2)⟩

private theorem sameID (rows : List Pair) (hu : (rows.map Pair.id).Nodup)
    (p q : Pair) (hp : p ∈ rows) (hq : q ∈ rows) (h : p.id = q.id) : p = q := by
  induction rows with
  | nil => simp at hp
  | cons i rows ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hp with hp | hp <;> rcases List.mem_cons.mp hq with hq | hq
    · exact hp.trans hq.symm
    · subst p
      exact False.elim (hu.1 (List.mem_map.mpr ⟨q, hq, h.symm⟩))
    · subst q
      exact False.elim (hu.1 (List.mem_map.mpr ⟨p, hp, h⟩))
    · exact ih hu.2 hp hq

/-- Disjointness of unit IDs, stronger than disjointness of row records. -/
theorem disjoint (rows : List Pair) (g t base : Int) (later : Bool)
    (hu : (rows.map Pair.id).Nodup) (i : Int)
    (hm : i ∈ (treated rows g).map Pair.id) :
    i ∉ (controls rows g t base later).map Pair.id := by
  intro hc
  obtain ⟨p, hp, hi⟩ := List.mem_map.mp hm
  obtain ⟨q, hq, hj⟩ := List.mem_map.mp hc
  obtain ⟨hpr, hpg⟩ := (treatedSpec rows g p).mp hp
  obtain ⟨hqr, hqg, _⟩ := (controlSpec rows g t base later q).mp hq
  have he := sameID rows hu p q hpr hqr (hi.trans hj.symm)
  subst q
  exact hqg hpg

structure Ensures (rows : List Pair) (g t base : Int) (later : Bool)
    (nt nc a b num den : Int) : Prop where
  valid : Requires rows g t base
  target : ∀ p, p ∈ treated rows g ↔ p ∈ rows ∧ p.cohort = g
  comparison : ∀ p, p ∈ controls rows g t base later ↔ p ∈ rows ∧ p.cohort ≠ g ∧
    (p.cohort = 0 ∨ (later = true ∧ 0 < p.cohort ∧ t < p.cohort ∧ base < p.cohort))
  separate : ∀ i ∈ (treated rows g).map Pair.id, i ∉ (controls rows g t base later).map Pair.id
  positive : 0 < nt ∧ 0 < nc ∧ 0 < den
  counts : nt = ((treated rows g).length : Int) ∧
    nc = ((controls rows g t base later).length : Int)
  sums : a = changeSum (treated rows g) ∧ b = changeSum (controls rows g t base later)
  exact : num * (nt * nc) = den * (a * nc - b * nt)

theorem sound (rows : List Pair) (g t base : Int) (later : Bool)
    (nt nc a b num den : Int)
    (h : accepts rows g t base later nt nc a b num den = true) :
    Ensures rows g t base later nt nc a b num den := by
  simp only [accepts, Bool.and_eq_true, requiresSpec, decide_eq_true_eq] at h
  obtain ⟨hr, ht, hc, hd, hnt, hnc, ha, hb, he⟩ := h
  exact ⟨hr, treatedSpec rows g, controlSpec rows g t base later,
    disjoint rows g t base later hr.unique, ⟨ht, hc, hd⟩, ⟨hnt, hnc⟩, ⟨ha, hb⟩, he⟩

theorem complete (rows : List Pair) (g t base : Int) (later : Bool)
    (nt nc a b num den : Int)
    (h : Ensures rows g t base later nt nc a b num den) :
    accepts rows g t base later nt nc a b num den = true := by
  simp only [accepts, Bool.and_eq_true, requiresSpec, decide_eq_true_eq]
  exact ⟨h.valid, h.positive.1, h.positive.2.1, h.positive.2.2, h.counts.1, h.counts.2,
    h.sums.1, h.sums.2, h.exact⟩

def shift (u : Int → Int) (v0 vt : Int) (p : Pair) : Pair :=
  { p with baseY := p.baseY + u p.id + v0, nowY := p.nowY + u p.id + vt }

private theorem shiftSum (rows : List Pair) (u : Int → Int) (v0 vt : Int) :
    changeSum (rows.map (shift u v0 vt)) =
    changeSum rows + (rows.length : Int) * (vt-v0) := by
  induction rows with
  | nil => simp [changeSum]
  | cons p rows ih =>
    unfold changeSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    simp only [shift]
    grind

private theorem shiftFilter (rows : List Pair) (f : Pair → Bool) (s : Pair → Pair)
    (hf : ∀ p, f (s p) = f p) :
    (rows.map s).filter f = (rows.filter f).map s := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    simp only [List.map_cons, List.filter_cons, hf, ih]
    split <;> rfl

/-- Unit-specific offsets and independent period offsets cancel exactly.
    The two change sums move; the certified contrast stays unchanged. -/
theorem translation (rows : List Pair) (g t base : Int) (later : Bool)
    (nt nc a b num den : Int)
    (h : accepts rows g t base later nt nc a b num den = true)
    (u : Int → Int) (v0 vt : Int) :
    accepts (rows.map (shift u v0 vt)) g t base later
      nt nc (a + nt * (vt-v0)) (b + nc * (vt-v0)) num den = true := by
  have hh := sound rows g t base later nt nc a b num den h
  have hr : Requires (rows.map (shift u v0 vt)) g t base := by
    refine ⟨hh.valid.periods, hh.valid.reference, ?_, ?_⟩
    · rw [List.map_map]
      exact hh.valid.unique
    · intro p hp
      obtain ⟨q, hq, he⟩ := List.mem_map.mp hp
      subst p
      exact hh.valid.labels q hq
  have ht : treated (rows.map (shift u v0 vt)) g =
      (treated rows g).map (shift u v0 vt) :=
    shiftFilter rows (fun p => decide (p.cohort = g)) _ (fun _ => rfl)
  have hc : controls (rows.map (shift u v0 vt)) g t base later =
      (controls rows g t base later).map (shift u v0 vt) :=
    shiftFilter rows (fun p => decide (p.cohort ≠ g ∧
      (p.cohort = 0 ∨ (later = true ∧ 0 < p.cohort ∧ max t base < p.cohort)))) _ (fun _ => rfl)
  simp only [accepts, Bool.and_eq_true, requiresSpec, decide_eq_true_eq, ht, hc,
    List.length_map, shiftSum]
  refine ⟨hr, hh.positive.1, hh.positive.2.1, hh.positive.2.2, hh.counts.1, hh.counts.2,
    ?_, ?_, ?_⟩
  · rw [hh.counts.1, hh.sums.1]
  · rw [hh.counts.2, hh.sums.2]
  · rw [hh.exact]
    grind

structure Cell where
  g : Int
  nt : Int
  num : Int
  den : Int

def mass (cells : List Cell) := (cells.map Cell.nt).sum

/-- Unreduced numerator and denominator of the weighted sum, before
    division by total mass. The empty list represents 0/1. -/
def weighted : List Cell → Int × Int
  | [] => (0, 1)
  | c :: cs =>
    let (p, q) := weighted cs
    (c.nt * c.num * q + c.den * p, c.den * q)

def aggregateAccepts (cells : List Cell) (total num den : Int) : Bool :=
  cells.all (fun c => decide (0 < c.g ∧ 0 < c.nt ∧ 0 < c.den)) &&
  decide ((cells.map Cell.g).Nodup ∧ 0 < total ∧ 0 < den ∧ total = mass cells ∧
    num * (total * (weighted cells).2) = den * (weighted cells).1)

theorem weightedPositive (cells : List Cell) (h : ∀ c ∈ cells, 0 < c.den) :
    0 < (weighted cells).2 := by
  induction cells with
  | nil => exact Int.zero_lt_one
  | cons c cs ih =>
    exact Int.mul_pos (h c (by simp)) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

/-- Any common scale K and scaled cell effects s c satisfying the input
    cross-products give the same weighted sum. No canonical form is needed. -/
theorem weightedScale (cells : List Cell) (K : Int) (s : Cell → Int)
    (h : ∀ c ∈ cells, c.den * s c = K * c.num) :
    K * (weighted cells).1 =
    (weighted cells).2 * (cells.map (fun c => c.nt * s c)).sum := by
  induction cells with
  | nil => simp [weighted]
  | cons c cs ih =>
    have h0 := h c (by simp)
    have h1 := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [weighted, List.map_cons, List.sum_cons]
    grind

structure AggregateEnsures (cells : List Cell) (total num den : Int) : Prop where
  valid : ∀ c ∈ cells, 0 < c.g ∧ 0 < c.nt ∧ 0 < c.den
  unique : (cells.map Cell.g).Nodup
  positive : 0 < total ∧ 0 < den ∧ 0 < (weighted cells).2
  weight : total = mass cells
  exact : num * (total * (weighted cells).2) = den * (weighted cells).1
  scaled : ∀ (K : Int) (s : Cell → Int), (∀ c ∈ cells, c.den * s c = K * c.num) →
    num * total * K = den * (cells.map (fun c => c.nt * s c)).sum

theorem aggregateSound (cells : List Cell) (total num den : Int)
    (h : aggregateAccepts cells total num den = true) :
    AggregateEnsures cells total num den := by
  simp only [aggregateAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hu, ht, hd, hm, he⟩ := h
  have hp := weightedPositive cells (fun c hc => (hv c hc).2.2)
  refine ⟨hv, hu, ⟨ht, hd, hp⟩, hm, he, ?_⟩
  intro K s hs
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp)
  have hw := weightedScale cells K s hs
  grind

theorem aggregateComplete (cells : List Cell) (total num den : Int)
    (h : AggregateEnsures cells total num den) :
    aggregateAccepts cells total num den = true := by
  simp only [aggregateAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨h.valid, h.unique, h.positive.1, h.positive.2.1, h.weight, h.exact⟩

#print axioms sound
#print axioms complete
#print axioms disjoint
#print axioms untreated
#print axioms translation
#print axioms weightedScale
#print axioms aggregateSound
#print axioms aggregateComplete

end EventKernel
