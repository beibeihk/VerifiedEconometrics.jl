import Universal

/- Certificate for a threshold score of a least-squares slope.
   Rows may repeat. All quantities are integers after clearing denominators.
   h = Sx - Dα and v = q(Sy - Dγ) - p h are primal approximations.
   w and z (z here denotes the mixed flow q z_y - p w) have zero group sums.
   The missing exact nuisance component of h is r/d. The theorem only
   assumes the three indicated scalar orthogonality relations. -/
namespace Reflection
open Certificate
set_option maxHeartbeats 2500000
variable {ι : Type}

def diff (a b : ι → Int) : ι → Int := fun i => a i - b i

theorem dotSwap (rows : List ι) (a b : ι → Int) :
    dot rows a b = dot rows b a := by
  induction rows with
  | nil => rfl
  | cons i rows ih => rw [dot_cons, dot_cons, ih, Int.mul_comm (a i)]

theorem diffRight (rows : List ι) (a b c : ι → Int) :
    dot rows a (diff b c) = dot rows a b - dot rows a c := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    simp only [dot_cons, ih, diff]
    grind

theorem scaledLeft (rows : List ι) (a b c : ι → Int) (d g : Int) :
    dot rows (fun i => d * a i - g * b i) c =
      d * dot rows a c - g * dot rows b c := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih => simp only [dot_cons, ih]; grind

def mid (rows : List ι) (h v w z : ι → Int) :=
  2 * dot rows h v - dot rows (diff h w) (diff v z)

/-- The reflected vector d(h−w)−2r has the same length as d(h−w). -/
theorem isometry (rows : List ι) (h w r : ι → Int) (d : Int)
    (hfit : d * dot rows r h = n2 rows r) (hw : dot rows r w = 0) :
    n2 rows (fun i => d * (diff h w) i - 2 * r i) = sq d * n2 rows (diff h w) := by
  rw [norm_linear, dotSwap rows (diff h w) r, diffRight, hw, Int.sub_zero]
  unfold sq
  grind

/-- Signed error of twice the exact threshold score times d.
    Replacing v by q K − p H reduces the question to a printed decimal boundary. -/
theorem enclosure (rows : List ι) (h v w z r : ι → Int) (d : Int)
    (hfit : d * dot rows r h = n2 rows r)
    (hw : dot rows r w = 0) (hz : dot rows r z = 0) :
    sq (2 * (d * dot rows h v - dot rows r v) - d * mid rows h v w z)
      ≤ sq d * (n2 rows (diff h w) * n2 rows (diff v z)) := by
  have cs := cauchy rows (fun i => d * diff h w i - 2 * r i) (diff v z)
  rw [isometry rows h w r d hfit hw, scaledLeft, diffRight rows r v z, hz] at cs
  rw [Int.mul_assoc] at cs
  have id : 2 * (d * dot rows h v - dot rows r v) - d * mid rows h v w z =
      d * dot rows (diff h w) (diff v z) - 2 * (dot rows r v - 0) := by
    unfold mid
    grind
  rw [id]
  exact cs

theorem strictSign (n d m R : Int)
    (hd : 0 < d) (hm : 0 < m) (hs : R < sq m)
    (h : sq (2*n - d*m) ≤ sq d * R) : 0 < n := by
  apply Classical.byContradiction
  intro hn
  have hn' : 0 ≤ -2*n := by omega
  have hp := Int.mul_pos hd hm
  have h1 := Int.mul_nonneg hn' (show 0 ≤ 2*(d*m) - 2*n by omega)
  have h2 := Int.mul_lt_mul_of_pos_left hs (Int.mul_pos hd hd)
  unfold sq at *
  grind

/-- Rounding can also combine independent blocks. A dyadic upper bound
    U/K on each square root is enough. No irrational arithmetic is trusted. -/
theorem scaledError (e d R U K : Int) (hd : 0 < d) (hk : 0 < K)
    (hu : 0 ≤ U) (hR : sq K * R ≤ sq U) (he : sq e ≤ sq d * R) :
    -(d*U) ≤ K*e ∧ K*e ≤ d*U := by
  have h0 : 0 ≤ d*U := Int.mul_nonneg (Int.le_of_lt hd) hu
  have h1 := Int.mul_le_mul_of_nonneg_left he (sq_nonneg K)
  have h2 := Int.mul_le_mul_of_nonneg_left hR (sq_nonneg d)
  have h3 : (K*e)*(K*e) ≤ (d*U)*(d*U) := by
    unfold sq at *
    grind
  apply Classical.byContradiction
  intro no
  have alt : K*e < -(d*U) ∨ d*U < K*e := by omega
  rcases alt with hl | hr
  · have claim := Int.mul_pos (show 0 < -(K*e)-d*U by omega) (show 0 < -(K*e)+d*U by omega)
    grind
  · have claim := Int.mul_pos (show 0 < K*e-d*U by omega) (show 0 < K*e+d*U by omega)
    grind

theorem sumErrors (rows : List ι) (e U : ι → Int) (d K : Int)
    (hs : ∀ i ∈ rows, -(d*U i) ≤ K*e i ∧ K*e i ≤ d*U i) :
    -(d * (rows.map U).sum) ≤ K * (rows.map e).sum ∧
     K * (rows.map e).sum ≤ d * (rows.map U).sum := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    have a := hs i (by simp)
    have b := ih (by intro j hj; exact hs j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

#print axioms isometry
#print axioms enclosure
#print axioms strictSign
#print axioms scaledError
#print axioms sumErrors
end Reflection
