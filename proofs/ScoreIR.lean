import Init

/- An integer intermediate language for exact econometric certificates.
   The front end clears denominators before constructing dot products.
   The kernel checks a tail-recursive lowering against a declarative sum. -/
namespace ScoreIR
abbrev Terms := List (Int × Int)
def dot (xs : Terms) : Int := (xs.map (fun p => p.1 * p.2)).sum

def loop (a : Int) : Terms → Int
  | [] => a
  | (x,y)::xs => loop (a + x*y) xs

theorem lowering (a : Int) (xs : Terms) : loop a xs = a + dot xs := by
  induction xs generalizing a with
  | nil => simp [loop,dot]
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [loop, ih]
    simp [dot, Int.add_assoc]

def run (xs : Terms) : Int := loop 0 xs
theorem compiled (xs : Terms) : run xs = dot xs := by
  simp [run,lowering]

structure Q where
  num : Int
  den : Int

structure Equation where
  terms : Terms
  rhs : Int

structure Contribution where
  terms : Terms
  den : Int

def recovered (xs : List Contribution) (vs : List Int) (t : Int) : Prop :=
  xs.length = vs.length ∧ ∀ pair ∈ xs.zip vs, 0 < pair.1.den ∧
      pair.1.terms ≠ [] ∧ pair.2 * pair.1.den = t * dot pair.1.terms

def reconstruct (xs : List Contribution) (vs : List Int) (t : Int) : Bool :=
  decide (xs.length = vs.length) &&
    (xs.zip vs).all (fun pair => decide (0 < pair.1.den ∧
      pair.1.terms ≠ [] ∧ pair.2 * pair.1.den = t * run pair.1.terms))

/-- CR0, cluster count only, or cluster and structural residual degrees of freedom. -/
inductive Rule where
  | raw
  | groups
  | iv (n : Int)

def factorOK (r : Rule) (g k : Int) (f : Q) : Bool :=
  match r with
  | .raw => decide (f.num = f.den)
  | .groups => decide (f.num * (g-1) = f.den * g)
  | .iv n => decide (g ≤ n ∧ k < n ∧ f.num * ((g-1)*(n-k)) = f.den * (g*(n-1)))

structure Column where
  beta : Q
  top : Terms
  bottom : Terms
  scale : Int
  score : List Int
  contributions : List Contribution

structure Program where
  labels : List Int
  factor : Q
  rule : Rule
  equations : List Equation
  columns : List Column
  covariance : List (List Q)

def pointOK (g : Nat) (s : Column) : Bool :=
  decide (0 < s.beta.den ∧ 0 < run s.bottom ∧
    s.beta.num * run s.bottom = s.beta.den * run s.top ∧
    0 < s.scale ∧ s.score.length = g ∧ s.score.sum = 0) &&
  reconstruct s.contributions s.score s.scale

def pointSpec (g : Nat) (s : Column) : Prop :=
  (0 < s.beta.den ∧ 0 < dot s.bottom ∧
  s.beta.num * dot s.bottom = s.beta.den * dot s.top ∧
  0 < s.scale ∧ s.score.length = g ∧ s.score.sum = 0) ∧
  recovered s.contributions s.score s.scale

def cellOK (f : Q) (x y : Column) (v : Q) : Bool :=
  decide (0 < v.den ∧
    v.num * (f.den * x.scale * y.scale) =
    v.den * f.num * run (x.score.zip y.score))

def cellSpec (f : Q) (x y : Column) (v : Q) : Prop :=
  0 < v.den ∧
    v.num * (f.den * x.scale * y.scale) =
    v.den * f.num * dot (x.score.zip y.score)

def accepts (p : Program) : Bool :=
  decide (1 < p.labels.length ∧ p.labels.Nodup ∧ 0 < p.factor.num ∧
    0 < p.factor.den ∧ 0 < p.equations.length ∧ 0 < p.columns.length ∧
    p.covariance.length = p.columns.length) &&
  factorOK p.rule p.labels.length p.columns.length p.factor &&
  p.equations.all (fun a => decide (a.terms ≠ [] ∧ run a.terms = a.rhs)) &&
  p.columns.all (pointOK p.labels.length) &&
  (p.columns.zip p.covariance).all fun row =>
    decide (row.2.length = p.columns.length) &&
    (p.columns.zip row.2).all (fun e => cellOK p.factor row.1 e.1 e.2)

structure Ensures (p : Program) : Prop where
  requires : 1 < p.labels.length ∧ p.labels.Nodup ∧ 0 < p.factor.num ∧
    0 < p.factor.den ∧ 0 < p.equations.length ∧ 0 < p.columns.length ∧
    p.covariance.length = p.columns.length
  adjustment : factorOK p.rule p.labels.length p.columns.length p.factor = true
  moments : ∀ a ∈ p.equations, a.terms ≠ [] ∧ dot a.terms = a.rhs
  points : ∀ s ∈ p.columns, pointSpec p.labels.length s
  sandwich : ∀ row ∈ p.columns.zip p.covariance, row.2.length = p.columns.length ∧
    ∀ e ∈ p.columns.zip row.2, cellSpec p.factor row.1 e.1 e.2

theorem sound (p : Program) (h : accepts p = true) : Ensures p := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    pointOK,reconstruct,cellOK,compiled] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

/-- A competing answer for the same pair of moments must agree as a fraction. -/
theorem unique (p : Program) (hp : accepts p = true) (s : Column) (hs : s ∈ p.columns)
    (a b : Int) (alt : a * dot s.bottom = b * dot s.top) :
    a * s.beta.den = s.beta.num * b := by
  obtain ⟨_,hpos,heq,_⟩ := ((sound p hp).points s hs).1
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hpos)
  calc
    a * s.beta.den * dot s.bottom = a * dot s.bottom * s.beta.den := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = b * dot s.top * s.beta.den := by rw [alt]
    _ = s.beta.den * dot s.top * b := by
      simp [Int.mul_comm, Int.mul_left_comm]
    _ = s.beta.num * dot s.bottom * b := by rw [heq]
    _ = s.beta.num * b * dot s.bottom := by
      simp [Int.mul_assoc, Int.mul_comm]

#print axioms lowering
#print axioms sound
#print axioms unique
end ScoreIR
