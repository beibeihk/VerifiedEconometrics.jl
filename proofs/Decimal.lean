import Reflection

/- Small proof target for a large sample. The two inequalities are strict, so
   neither a decimal tie nor zero identifying variation can pass. -/
namespace Decimal
open Certificate Reflection
set_option maxHeartbeats 3000000
variable {ι : Type}

structure Moments where
  hh : Int
  hk : Int
  aa : Int
  ab : Int
  bb : Int

def summarize (xs : List ι) (h k w z : ι → Int) : Moments :=
  ⟨dot xs h h, dot xs h k, n2 xs (diff h w),
   dot xs (diff h w) (diff k z), n2 xs (diff k z)⟩

def center (b : Moments) (p q : Int) : Int :=
  q * (2 * b.hk - b.ab) - p * (2 * b.hh - b.aa)
def radius2 (b : Moments) (p q : Int) : Int :=
  b.aa * (sq q * b.bb + sq p * b.aa - 2 * p * q * b.ab)

def acceptsSide (b : Moments) (p q : Int) : Bool :=
  decide (0 < center b p q ∧ radius2 b p q < sq (center b p q))

def accepts (b : Moments) (L H Q : Int) : Bool :=
  decide (L < H ∧ 0 < Q) && acceptsSide b L Q && acceptsSide b (-H) (-Q)

theorem mix (xs : List ι) (a b c : ι → Int) (p q : Int) :
    dot xs a (fun i => q * b i - p * c i) = q * dot xs a b - p * dot xs a c := by
  rw [dotSwap, scaledLeft, dotSwap xs b, dotSwap xs c]

def cross (xs : List ι) (h r k : ι → Int) (d : Int) :=
  d * dot xs h k - dot xs r k

theorem side (xs : List ι) (h k w z r : ι → Int) (d p q : Int)
    (hd : 0 < d) (hfit : d * dot xs r h = n2 xs r)
    (hw : dot xs r w = 0) (hz : dot xs r z = 0)
    (ok : acceptsSide (summarize xs h k w z) p q = true) :
    p * cross xs h r h d < q * cross xs h r k d := by
  have hz' : dot xs r (fun i => q * z i - p * w i) = 0 := by
    rw [mix, hw, hz]; simp
  have st := Reflection.enclosure xs h (fun i => q * k i - p * h i) w (fun i => q * z i - p * w i) r d hfit hw hz'
  have dh : diff (fun i => q * k i - p * h i) (fun i => q * z i - p * w i) =
      fun i => q * diff k z i - p * diff h w i := by
    funext i; unfold diff; grind
  have eqm : mid xs h (fun i => q * k i - p * h i) w (fun i => q * z i - p * w i) =
      center (summarize xs h k w z) p q := by
    unfold mid
    rw [dh, mix, mix]
    simp only [center, summarize, n2]
    grind
  have eqr : n2 xs (diff h w) *
        n2 xs (diff (fun i => q * k i - p * h i) (fun i => q * z i - p * w i)) =
      radius2 (summarize xs h k w z) p q := by
    rw [dh, norm_linear, dotSwap xs (diff k z)]
    simp only [radius2, summarize]
    grind
  rw [eqm, eqr] at st
  simp only [acceptsSide, decide_eq_true_eq] at ok
  have sign := strictSign _ _ _ _ hd ok.1 ok.2 st
  rw [mix, mix] at sign
  unfold cross
  grind

/-- The slope numerator B and denominator A need no explicit division.
    The accepted table cell entails A > 0 and L*A < Q*B < H*A. -/
theorem sound (xs : List ι) (h k w z r : ι → Int) (d L H Q : Int)
    (hd : 0 < d) (hfit : d * dot xs r h = n2 xs r)
    (hw : dot xs r w = 0) (hz : dot xs r z = 0)
    (ok : accepts (summarize xs h k w z) L H Q = true) :
    0 < cross xs h r h d ∧
    L * cross xs h r h d < Q * cross xs h r k d ∧
    Q * cross xs h r k d < H * cross xs h r h d := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  have lo := side xs h k w z r d L Q hd hfit hw hz ok.1.2
  have hi := side xs h k w z r d (-H) (-Q) hd hfit hw hz ok.2
  rw [Int.neg_mul, Int.neg_mul] at hi
  refine ⟨?_,lo,by omega⟩
  apply Classical.byContradiction
  intro wrong
  have bad := Int.mul_nonneg (show 0 ≤ H-L by omega)
      (show 0 ≤ -cross xs h r h d by omega)
  grind

#print axioms side
#print axioms sound
end Decimal
