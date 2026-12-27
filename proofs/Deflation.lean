import Universal

/-! One exact direction inside a reflected error bound.
    We remove the known projection from both arguments, without divisions
    or real square roots. Index lists may have any finite length. -/
namespace Deflation
open Certificate
set_option maxHeartbeats 2000000
variable {ι : Type}

/-- Scalar multiple of the component of f perpendicular to s. -/
def remove (rows : List ι) (s f : ι → Int) (i : ι) : Int :=
  n2 rows s * f i - dot rows s f * s i

private theorem symmetric (rows : List ι) (f s : ι → Int) :
    dot rows f s = dot rows s f := by
  induction rows with
  | nil => rfl
  | cons i rows ih => rw [dot_cons, dot_cons, ih, Int.mul_comm (f i)]

private theorem scaledLeft (rows : List ι) (f v s : ι → Int) (t c : Int) :
    dot rows (fun i => t * f i - c * s i) v =
      t * dot rows f v - c * dot rows s v := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih => simp only [dot_cons, ih]; grind

theorem perpendicular (rows : List ι) (s f : ι → Int) :
    dot rows (remove rows s f) s = 0 := by
  unfold remove
  rw [scaledLeft, symmetric rows f s]
  unfold n2
  grind

theorem inner (rows : List ι) (s f v : ι → Int) :
    dot rows (remove rows s f) (remove rows s v) =
      n2 rows s * (n2 rows s * dot rows f v - dot rows s f * dot rows s v) := by
  rw [symmetric, show remove rows s v =
       (fun i => n2 rows s * v i - dot rows s v * s i) by rfl,
      scaledLeft, symmetric rows s (remove rows s f), perpendicular, Int.mul_zero,
      Int.sub_zero, symmetric rows v (remove rows s f)]
  unfold remove
  rw [scaledLeft]

theorem norm (rows : List ι) (s f : ι → Int) :
    n2 rows (remove rows s f) = n2 rows s * (n2 rows s * n2 rows f - sq (dot rows s f)) :=
  inner rows s f f

/-- Cauchy–Schwarz on the complement of one nonzero direction. -/
theorem gram (rows : List ι) (s f v : ι → Int) (hs : 0 < n2 rows s) :
    sq (n2 rows s * dot rows f v - dot rows s f * dot rows s v) ≤
      (n2 rows s * n2 rows f - sq (dot rows s f)) *
      (n2 rows s * n2 rows v - sq (dot rows s v)) := by
  have hc := cauchy rows (remove rows s f) (remove rows s v)
  rw [inner, norm, norm] at hc
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hs hs)
  have scaleSq (t u : Int) : sq (t*u) = t*t * sq u := by unfold sq; grind
  have scaleProd (t u w : Int) : t*u * (t*w) = t*t * (u*w) := by grind
  rw [scaleSq, scaleProd] at hc
  exact hc

/-- Isometry and the known moment on s suffice; no explicit matrix for the
    reflection is needed. The two factors on the right are nonnegative by
    the original Cauchy–Schwarz theorem. -/
theorem enclosure (rows : List ι) (a v s f : ι → Int)
    (hs : 0 < n2 rows s) (hn : n2 rows f = n2 rows a)
    (hm : dot rows s f = dot rows s a) :
    sq (n2 rows s * dot rows f v - dot rows s a * dot rows s v) ≤
      (n2 rows s * n2 rows a - sq (dot rows s a)) *
      (n2 rows s * n2 rows v - sq (dot rows s v)) := by
  have hc := gram rows s f v hs
  rw [hn, hm] at hc
  exact hc

/-- The integer vector f represents d times the reflected error. -/
theorem scaled (rows : List ι) (a v s f : ι → Int) (d : Int)
    (hs : 0 < n2 rows s) (hn : n2 rows f = sq d * n2 rows a)
    (hm : dot rows s f = d * dot rows s a) :
    sq (n2 rows s * dot rows f v - d * dot rows s a * dot rows s v) ≤
      sq d * ((n2 rows s * n2 rows a - sq (dot rows s a)) *
              (n2 rows s * n2 rows v - sq (dot rows s v))) := by
  have hc := gram rows s f v hs
  have hscale (t A c : Int) :
      t * (sq d * A) - sq (d*c) = sq d * (t*A - sq c) := by unfold sq; grind
  rw [hn, hm, hscale, Int.mul_assoc (sq d)] at hc
  exact hc

/-- Direct form for f = d a − 2 r, where r is the nuisance projection of
    d a. Only two scalar identities about r are used. -/
theorem projected (rows : List ι) (a v s r : ι → Int) (d : Int)
    (hs : 0 < n2 rows s)
    (hr : d * dot rows r a = n2 rows r)
    (horth : dot rows s r = 0) :
    sq (n2 rows s * (d * dot rows a v - 2 * dot rows r v)
          - d * dot rows s a * dot rows s v) ≤
      sq d * ((n2 rows s * n2 rows a - sq (dot rows s a)) *
              (n2 rows s * n2 rows v - sq (dot rows s v))) := by
  have hn : n2 rows (fun i => d * a i - 2 * r i) = sq d * n2 rows a := by
    rw [norm_linear, symmetric rows a r, ← hr]
    unfold sq
    grind
  have hm : dot rows s (fun i => d * a i - 2 * r i) = d * dot rows s a := by
    rw [symmetric, scaledLeft, symmetric rows a s, symmetric rows r s, horth,
      Int.mul_zero, Int.sub_zero]
  have h := scaled rows a v s (fun i => d * a i - 2 * r i) d hs hn hm
  rw [scaledLeft] at h
  exact h

/-- In squared units, removing a direction cannot enlarge the radius.
    The interval center also moves; radius alone is not an acceptance gate. -/
theorem radius (rows : List ι) (a v s : ι → Int) :
    (n2 rows s * n2 rows a - sq (dot rows s a)) *
    (n2 rows s * n2 rows v - sq (dot rows s v)) ≤
    sq (n2 rows s) * (n2 rows a * n2 rows v) := by
  have hc := cauchy rows s v
  have h1 := sq_nonneg (dot rows s a)
  have h2 := sq_nonneg (dot rows s v)
  have h3 := Int.mul_nonneg (n2_nonneg rows s) (n2_nonneg rows a)
  have step1 := Int.mul_le_mul_of_nonneg_right
    (show n2 rows s * n2 rows a - sq (dot rows s a) ≤ n2 rows s * n2 rows a by omega)
    (show 0 ≤ n2 rows s * n2 rows v - sq (dot rows s v) by omega)
  have step2 := Int.mul_le_mul_of_nonneg_left
    (show n2 rows s * n2 rows v - sq (dot rows s v) ≤ n2 rows s * n2 rows v by omega)
    h3
  have iden : n2 rows s * n2 rows a * (n2 rows s * n2 rows v) =
      sq (n2 rows s) * (n2 rows a * n2 rows v) := by unfold sq; grind
  rw [iden] at step2
  exact Int.le_trans step1 step2

/-- Containment is stronger than comparing radii. Every possible inner
    product z in the shifted interval belongs to the undeflated interval.
    This includes exact deflation, where one Gram slack is zero. -/
theorem nested (t A V c d z : Int) (ht : 0 < t) (hA : 0 ≤ A)
    (hc : sq c ≤ t*A) (hd : sq d ≤ t*V)
    (hz : sq (t*z - c*d) ≤ (t*A - sq c)*(t*V - sq d)) :
    sq z ≤ A*V := by
  by_cases h : t*A = sq c
  · rw [h, Int.sub_self, Int.zero_mul] at hz
    have hn := sq_nonneg (t*z-c*d)
    have he : (t*z-c*d)*(t*z-c*d) = 0 := by
      change sq (t*z-c*d) = 0
      omega
    have heq : t*z = c*d := by
      have hzero := Int.mul_eq_zero.mp he
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hd (sq_nonneg c)
    have id1 : (t*t)*sq z = sq c*sq d := by
      have heq2 := congrArg sq heq
      unfold sq at *
      grind
    have id2 : sq c*(t*V) = (t*t)*(A*V) := by rw [← h]; grind
    rw [← id1, id2] at hmul
    exact Int.le_of_mul_le_mul_left hmul (Int.mul_pos ht ht)
  · have hp := Int.mul_pos ht (show 0 < t*A - sq c by omega)
    have hplus := Int.mul_nonneg hA
      (show 0 ≤ (t*A - sq c)*(t*V - sq d) - sq (t*z - c*d) by omega)
    have hsq := Int.mul_nonneg (Int.le_of_lt ht) (sq_nonneg (A*d-c*z))
    have iden :
        (t*(t*A - sq c))*(A*V - sq z) =
        A*((t*A - sq c)*(t*V - sq d) - sq (t*z - c*d)) +
        t*sq (A*d-c*z) := by
      unfold sq
      grind
    have hmul : t*(t*A - sq c)*0 ≤ t*(t*A - sq c)*(A*V - sq z) := by
      rw [Int.mul_zero, iden]
      exact Int.add_nonneg hplus hsq
    have h0 := Int.le_of_mul_le_mul_left hmul hp
    omega

/-- The scaled form used when the reflected vector is encoded with a
    denominator d0. Substitute z = ⟨f,v⟩ and c = ⟨s,a⟩. -/
theorem scaledNested (t A V c d z d0 : Int) (ht : 0 < t) (hA : 0 ≤ A)
    (hc : sq c ≤ t*A) (hd : sq d ≤ t*V)
    (hz : sq (t*z - d0*c*d) ≤ sq d0 * ((t*A - sq c)*(t*V - sq d))) :
    sq z ≤ sq d0 * (A*V) := by
  have iden : t * (sq d0*A) - sq (d0*c) = sq d0 * (t*A - sq c) := by
    unfold sq
    grind
  have hprod := Int.mul_nonneg (sq_nonneg d0) (show 0 ≤ t*A - sq c by omega)
  rw [← iden] at hprod
  rw [← Int.mul_assoc, ← iden] at hz
  rw [← Int.mul_assoc]
  exact nested t (sq d0*A) V (d0*c) d z ht
    (Int.mul_nonneg (sq_nonneg d0) hA) (by omega) hd hz

#print axioms nested
#print axioms scaledNested
#print axioms gram
#print axioms enclosure
#print axioms scaled
#print axioms projected
#print axioms radius
end Deflation
