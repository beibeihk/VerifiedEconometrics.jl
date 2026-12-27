import Deflation

/-!
Two known fixed directions of a reflection.  No normalization or division is
required.  The second direction is t z - (w · z) w, where t = w · w.
All sums use the same finite list, with repetitions allowed.
-/
namespace Compression
open Certificate

set_option maxHeartbeats 2000000
variable {ι : Type}

/-- t times the inner product after projecting away w. -/
def cross (rows : List ι) (w a v : ι → Int) : Int :=
  n2 rows w * dot rows a v - dot rows w a * dot rows w v

def energy (rows : List ι) (w a : ι → Int) : Int :=
  n2 rows w * n2 rows a - sq (dot rows w a)

/-- t u times the residual squared norm after both directions, u = energy w z. -/
def remaining (rows : List ι) (w z a : ι → Int) : Int :=
  energy rows w z * energy rows w a - sq (cross rows w z a)

def denominator (rows : List ι) (w z : ι → Int) : Int :=
  n2 rows w * energy rows w z

/-- Center numerator for M + ⟨Ra, v⟩. -/
def center (rows : List ι) (w z a v : ι → Int) (M : Int) : Int :=
  denominator rows w z * M +
  energy rows w z * dot rows w a * dot rows w v +
  cross rows w z a * cross rows w z v

private theorem cancelGram (t u A V e f D : Int) (ht : 0 < t)
    (h : sq ((t*u)*(t*D) - (t*e)*(t*f)) ≤
         ((t*u)*(t*A) - sq (t*e)) * ((t*u)*(t*V) - sq (t*f))) :
    sq (u*D-e*f) ≤ (u*A-sq e)*(u*V-sq f) := by
  have pull (B c d : Int) : (t*u)*(t*B) - (t*c)*(t*d) = (t*t)*(u*B-c*d) := by grind
  have push (x y : Int) : (t*t*x)*(t*t*y) = t*t*(t*t)*(x*y) := by grind
  have hp := Int.mul_pos ht ht
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hp hp)
  unfold sq at h ⊢
  rw [pull D e f, pull A e e, pull V f f, push, push] at h
  exact h

theorem gram (rows : List ι) (w z a v : ι → Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z) :
    sq (energy rows w z * cross rows w a v - cross rows w z a * cross rows w z v) ≤
      remaining rows w z a * remaining rows w z v := by
  have hp : 0 < n2 rows (Deflation.remove rows w z) := by
    rw [Deflation.norm]
    exact Int.mul_pos ht hu
  have h := Deflation.gram rows (Deflation.remove rows w z)
    (Deflation.remove rows w a) (Deflation.remove rows w v) hp
  simp only [Deflation.norm, Deflation.inner] at h
  exact cancelGram (n2 rows w) (energy rows w z) (energy rows w a) (energy rows w v)
    (cross rows w z a) (cross rows w z v) (cross rows w a v) ht h

theorem remaining_nonneg (rows : List ι) (w z a : ι → Int)
    (ht : 0 < n2 rows w) : 0 ≤ remaining rows w z a :=
  Int.sub_nonneg_of_le (Deflation.gram rows w z a ht)

theorem nested (rows : List ι) (w z a v : ι → Int) (E k : Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z)
    (h : sq (energy rows w z * E - k * cross rows w z a * cross rows w z v) ≤
        sq k * (remaining rows w z a * remaining rows w z v)) :
    sq E ≤ sq k * (energy rows w a * energy rows w v) :=
  Deflation.scaledNested (energy rows w z) (energy rows w a) (energy rows w v)
    (cross rows w z a) (cross rows w z v) E k hu
    (Int.sub_nonneg_of_le (cauchy rows w a))
    (Deflation.gram rows w z a ht) (Deflation.gram rows w z v ht) h

/-- Every admissible Y/k in the two-direction interval is already in
    the one-direction interval, even when a residual energy vanishes. -/
theorem centeredNested (rows : List ι) (w z a v : ι → Int) (k M Y : Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z)
    (h : sq (denominator rows w z * Y - k * center rows w z a v M) ≤
        sq k * (remaining rows w z a * remaining rows w z v)) :
    sq (n2 rows w * (Y - k*M) - k * dot rows w a * dot rows w v) ≤
      sq k * (energy rows w a * energy rows w v) := by
  apply nested rows w z a v _ k ht hu
  have he : energy rows w z * (n2 rows w * (Y - k*M) - k * dot rows w a * dot rows w v)
      - k * cross rows w z a * cross rows w z v =
      denominator rows w z * Y - k * center rows w z a v M := by
    unfold center denominator
    grind
  rw [he]
  exact h

/-- F = k Ra, with k clearing denominators.  Only the norm and two moments
    of F are needed.  No matrix implementation is assumed. -/
theorem scaled (rows : List ι) (w z a v F : ι → Int) (k M : Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z)
    (hn : n2 rows F = sq k * n2 rows a)
    (hw : dot rows w F = k * dot rows w a)
    (hz : dot rows z F = k * dot rows z a) :
    sq (denominator rows w z * (k*M + dot rows F v) - k * center rows w z a v M) ≤
      sq k * (remaining rows w z a * remaining rows w z v) := by
  have h := gram rows w z F v ht hu
  have hm : cross rows w z F = k * cross rows w z a := by
    unfold cross
    rw [hw, hz]
    grind
  have hr : remaining rows w z F = sq k * remaining rows w z a := by
    unfold remaining
    rw [hm]
    unfold energy
    rw [hn, hw]
    unfold sq
    grind
  have he : denominator rows w z * (k*M + dot rows F v) - k * center rows w z a v M =
      energy rows w z * cross rows w F v - cross rows w z F * cross rows w z v := by
    rw [hm]
    unfold center denominator cross
    rw [hw]
    grind
  rw [hr, Int.mul_assoc] at h
  rw [he]
  exact h

theorem enclosure (rows : List ι) (w z a v F : ι → Int) (M : Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z)
    (hn : n2 rows F = n2 rows a)
    (hw : dot rows w F = dot rows w a)
    (hz : dot rows z F = dot rows z a) :
    sq (denominator rows w z * (M + dot rows F v) - center rows w z a v M) ≤
      remaining rows w z a * remaining rows w z v := by
  simpa only [sq, Int.one_mul] using scaled rows w z a v F 1 M ht hu
    (by simpa only [sq, Int.one_mul] using hn) (by simpa using hw) (by simpa using hz)

private theorem symmetric (rows : List ι) (x y : ι → Int) :
    dot rows x y = dot rows y x := by
  induction rows with
  | nil => rfl
  | cons i rows ih => rw [dot_cons, dot_cons, ih, Int.mul_comm (x i)]

private theorem linear (rows : List ι) (p a r : ι → Int) (k : Int) :
    dot rows p (fun i => k * a i - 2 * r i) = k * dot rows p a - 2 * dot rows p r := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih => simp only [dot_cons, ih]; grind

/-- Supply the complementary projection directly: F = k a - 2 r. -/
theorem projected (rows : List ι) (w z a v r : ι → Int) (k M : Int)
    (ht : 0 < n2 rows w) (hu : 0 < energy rows w z)
    (hr : k * dot rows r a = n2 rows r)
    (hw : dot rows w r = 0) (hz : dot rows z r = 0) :
    sq (denominator rows w z * (k*M + (k*dot rows a v - 2*dot rows r v)) -
      k * center rows w z a v M) ≤
      sq k * (remaining rows w z a * remaining rows w z v) := by
  have hn : n2 rows (fun i => k * a i - 2 * r i) = sq k * n2 rows a := by
    rw [norm_linear, symmetric rows a r, ← hr]
    unfold sq
    grind
  have h := scaled rows w z a v (fun i => k * a i - 2 * r i) k M ht hu hn
    (by rw [linear, hw, Int.mul_zero, Int.sub_zero])
    (by rw [linear, hz, Int.mul_zero, Int.sub_zero])
  rw [symmetric rows _ v, linear, symmetric rows v a, symmetric rows v r] at h
  exact h

/-- A strict sign certificate. Ties do not establish strict positivity. -/
theorem strict (D C B k Y : Int) (hD : 0 < D) (hk : 0 < k)
    (hC : 0 < C) (hB : B < sq C) (hY : sq (D*Y - k*C) ≤ sq k * B) :
    0 < Y := by
  by_cases h : 0 < Y
  · exact h
  have hneg := Int.mul_nonneg (Int.le_of_lt hD) (show 0 ≤ -Y by omega)
  have hp := Int.mul_pos hk hC
  have h1 : 0 ≤ k*C - D*Y - k*C := by rw [Int.mul_neg] at hneg; omega
  have h2 : 0 ≤ k*C - D*Y + k*C := by omega
  have h3 := Int.mul_nonneg h1 h2
  have h4 := Int.mul_lt_mul_of_pos_left hB (Int.mul_pos hk hk)
  have eqn : (k*C - D*Y - k*C) * (k*C - D*Y + k*C) =
      sq (D*Y - k*C) - sq k * sq C := by unfold sq; grind
  rw [eqn] at h3
  change sq k * B < sq k * sq C at h4
  omega

#print axioms gram
#print axioms remaining_nonneg
#print axioms nested
#print axioms centeredNested
#print axioms scaled
#print axioms enclosure
#print axioms projected
#print axioms strict
end Compression
