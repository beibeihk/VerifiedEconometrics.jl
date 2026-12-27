import Init
/- Conditional uncertainty bound for an eight-cell two-way FE design.
   Order 11,12,13,21,22,23,31,32. Missing 33. Units 1/10000.
   q scales a rational change in fitted parameters to integer coordinates.
   The condition in bound is stationarity in that direction, an explicit
   mathematical hypothesis. This file is independent of the numerical code. -/
namespace Cycle
set_option maxHeartbeats 3000000
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int

def sq (x : Int) := x*x
theorem nn (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg hn hn

def n2 (z : V) :=
  sq z.a + sq z.b + sq z.c + sq z.d + sq z.e + sq z.f + sq z.g + sq z.h

def model (b i j k l m n : Int) : V :=
  ⟨b+i+l, i+m, i+n, j+l, j+m, j+n, k+l, k+m⟩

def target (z : V) := z.a - z.b - z.d + z.e
def nuisance (z : V) := z.b - z.c - z.e + z.f

theorem contrast (b i j k l m n : Int) :
    target (model b i j k l m n) = b ∧ nuisance (model b i j k l m n) = 0 := by
  simp only [target, nuisance, model]
  omega

theorem fourCycle (z : V) : sq (target z) ≤ 4 * n2 z := by
  have h : 4 * n2 z - sq (target z) =
      sq (z.a+z.b+z.d+z.e) + sq (z.a+z.b-z.d-z.e) + sq (z.a-z.b+z.d-z.e)
      + 4 * (sq z.c + sq z.f + sq z.g + sq z.h) := by
    unfold target sq n2
    simp only [sq]
    grind
  have h1 := nn (z.a+z.b+z.d+z.e)
  have h2 := nn (z.a+z.b-z.d-z.e)
  have h3 := nn (z.a-z.b+z.d-z.e)
  have hc := nn z.c
  have hf := nn z.f
  have hg := nn z.g
  have hh := nn z.h
  omega

theorem projection (z : V) (q : Int) (h : n2 z = q * z.a) : n2 z ≤ sq q := by
  have iden : sq q - n2 z =
      sq (q-z.a) + sq z.b + sq z.c + sq z.d + sq z.e + sq z.f + sq z.g + sq z.h := by
    unfold n2 sq at *
    grind
  have h1 := nn (q-z.a)
  have hb := nn z.b
  have hc := nn z.c
  have hd := nn z.d
  have he := nn z.e
  have hf := nn z.f
  have hg := nn z.g
  have hh := nn z.h
  omega

/-- The candidate residual is (1,10000,-10000,0,-10000,10000,0,0).
    At a stationary solution its new residual is orthogonal to the change z.
    The conclusion bounds the scaled slope displacement by 2*|q|. -/
theorem bound (b i j k l m n q : Int)
    (stationary : n2 (model b i j k l m n) =
      q * (model b i j k l m n).a + 10000*q*nuisance (model b i j k l m n)) :
    sq b ≤ 4 * sq q := by
  have hw := contrast b i j k l m n
  rw [hw.2, Int.mul_zero, Int.add_zero] at stationary
  have hp := projection _ _ stationary
  have hc := fourCycle (model b i j k l m n)
  rw [hw.1] at hc
  omega

/-- The entire interval rounds to 1.250 at three decimal places. -/
theorem threePlaces (b q : Int) (hq : 0 < q) (h : sq b ≤ 4 * sq q) :
    12495*q < 12499*q + b ∧ 12499*q + b < 12505*q := by
  have hpos : 0 < q*q := Int.mul_pos hq hq
  apply Classical.byContradiction
  intro bad
  unfold sq at h
  have h1 : b ≤ -(4*q) ∨ 6*q ≤ b := by omega
  rcases h1 with hleft | hright
  · have hn := Int.mul_nonneg (show 0 ≤ -b - 4*q by omega) (show 0 ≤ -b + 4*q by omega)
    grind
  · have hn := Int.mul_nonneg (show 0 ≤ b - 6*q by omega) (show 0 ≤ b + 6*q by omega)
    grind

#print axioms contrast
#print axioms bound
#print axioms threePlaces
end Cycle
