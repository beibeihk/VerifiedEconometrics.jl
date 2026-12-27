import Init

/-! A fold assignment contains one (cluster, fold) pair per observation.
Repeated rows are permitted. Only the supplied partition is certified. -/
namespace FoldGuard

def count (rows : List (Int × Int)) : Nat :=
  (rows.map Prod.snd).eraseDups.length

def Numbered (rows : List (Int × Int)) : Prop :=
  2 ≤ count rows ∧
  (∀ x ∈ rows, 1 ≤ x.2 ∧ x.2 ≤ (count rows : Int)) ∧
  (∀ i : Nat, i < count rows → ∃ x ∈ rows, x.2 = (i : Int) + 1)

def Protected (rows : List (Int × Int)) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, x.1 = y.1 → x.2 = y.2

def accepts (rows : List (Int × Int)) : Bool :=
  let K := count rows
  (decide (2 ≤ K) &&
    (rows.all (fun x => decide (1 ≤ x.2 ∧ x.2 ≤ (K : Int))) &&
      (List.range K).all (fun i => rows.any (fun x => decide (x.2 = (i : Int) + 1))))) &&
  rows.all (fun x => rows.all (fun y => decide (x.1 = y.1 → x.2 = y.2)))

theorem spec (rows : List (Int × Int)) :
    accepts rows = true ↔ Numbered rows ∧ Protected rows := by
  simp only [accepts, Numbered, Protected, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range]

theorem sound {rows : List (Int × Int)} (h : accepts rows = true) :
    Numbered rows ∧ Protected rows := (spec rows).mp h

def train (rows : List (Int × Int)) (k : Int) : List (Int × Int) :=
  rows.filter (fun x => decide (x.2 ≠ k))

def holdout (rows : List (Int × Int)) (k : Int) : List (Int × Int) :=
  rows.filter (fun x => decide (x.2 = k))

/-- Every legal fold has both evaluation data and training data. -/
theorem coverage {rows : List (Int × Int)} (h : accepts rows = true) (k : Int)
    (hk : 1 ≤ k ∧ k ≤ (count rows : Int)) :
    (∃ x, x ∈ train rows k) ∧ (∃ y, y ∈ holdout rows k) := by
  obtain ⟨hK, _, labels⟩ := (sound h).1
  obtain ⟨x, hx, he⟩ := labels (if k = 1 then 1 else 0) (by split <;> omega)
  obtain ⟨y, hy, hf⟩ := labels (k-1).toNat (by omega)
  simp only [train, holdout, List.mem_filter, decide_eq_true_eq]
  exact ⟨⟨x, hx, by split at he <;> omega⟩, ⟨y, hy, by omega⟩⟩

/-- A cluster cannot simultaneously occur in training and evaluation. -/
theorem noLeak {rows : List (Int × Int)} (h : accepts rows = true) (k g : Int) :
    ¬ (g ∈ (train rows k).map Prod.fst ∧ g ∈ (holdout rows k).map Prod.fst) := by
  simp only [train, holdout, List.mem_map, List.mem_filter, decide_eq_true_eq]
  rintro ⟨⟨x, ⟨hx, hne⟩, hg⟩, ⟨y, ⟨hy, he⟩, hg'⟩⟩
  exact hne (((sound h).2 x hx y hy (hg.trans hg'.symm)).trans he)

example : accepts [(11,1),(11,1),(12,1),(21,2),(22,2)] = true := by decide +kernel
example : accepts [(-2,3),(0,1),(4,2)] = true := by decide +kernel
example : accepts [(11,1),(11,2),(21,2)] = false := by decide +kernel
example : accepts [(11,1),(21,3)] = false := by decide +kernel
example : accepts [(11,0),(21,1)] = false := by decide +kernel
example : accepts [(11,1),(21,1)] = false := by decide +kernel
example : accepts [] = false := by decide +kernel

#print axioms sound
#print axioms coverage
#print axioms noLeak
end FoldGuard
