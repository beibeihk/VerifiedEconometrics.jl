import EventKernel

/- A small typed intermediate representation for an entire balanced-panel design.
   Rows outside the comparison remain present. Unsupported values use den=0,
   which can never be confused with a certified zero. -/
namespace EventProgram
set_option maxHeartbeats 1000000

structure Plan where
  lo : Int
  hi : Int
  es : List Int
  later : Bool
  common : Bool
  scale : Int
  minT : Int
  minC : Int
  full : Bool

structure History where
  id : Int
  onset : Int
  ys : List Int

structure Step where
  g : Int
  e : Int
  code : Nat
  nt : Int
  nc : Int
  a : Int
  b : Int
  num : Int
  den : Int
  used : Bool

structure Effect where
  e : Int
  code : Nat
  num : Int
  den : Int
  weight : Int
  cohorts : List Int

def requires (p : Plan) (xs : List History) : Bool :=
  decide (0 < p.lo ∧ p.lo ≤ p.hi ∧ 0 < p.scale ∧ 0 < p.minT ∧ 0 < p.minC) &&
  !p.es.isEmpty && decide p.es.Nodup && !xs.isEmpty &&
  decide (xs.map History.id).Nodup &&
  xs.all (fun h => decide (0 ≤ h.onset ∧ (h.ys.length : Int) = p.hi - p.lo + 1))

-- Structural recursion keeps normalization independent of VM evaluation.
def insertCohort (g : Int) : List Int → List Int
  | [] => [g]
  | h :: hs => if g < h then g :: h :: hs else if g = h then h :: hs
                else h :: insertCohort g hs

def groups (p : Plan) (xs : List History) : List Int :=
  xs.foldr (fun h gs => if p.lo ≤ h.onset ∧ h.onset ≤ p.hi
            then insertCohort h.onset gs else gs) []

def pairsFor (p : Plan) (xs : List History) (g e : Int) : List EventKernel.Pair :=
  xs.map fun h => ⟨h.id, h.onset, h.ys[(g-1-p.lo).toNat]?.getD 0,
                      h.ys[(g+e-p.lo).toNat]?.getD 0⟩

def counts (p : Plan) (xs : List History) (g e : Int) : Int × Int :=
  let t := g+e
  let nt := (xs.filter fun h => h.onset == g).length
  let nc := (xs.filter fun h => h.onset != g &&
    (h.onset == 0 || (p.later && decide (max t (g-1) < h.onset)))).length
  (nt, nc)

-- Codes: 0 ok, 1 reference, 2 no base, 3 outside, 4 no controls, 5 unsupported.
def status (p : Plan) (xs : List History) (g e : Int) : Nat :=
  if e = -1 then 1 else if g-1 < p.lo then 2 else
  if g+e < p.lo ∨ p.hi < g+e then 3 else
  if (counts p xs g e).2 = 0 then 4 else 0

def useCell (p : Plan) (xs : List History) (g e : Int) : Bool :=
  status p xs g e == 0 &&
  (!p.common || p.es.all (fun j => j == -1 || status p xs g j == 0))

def cellShape (p : Plan) (xs : List History) (c : Step) : Bool :=
  (c.nt,c.nc) == counts p xs c.g c.e &&
  c.code == status p xs c.g c.e && c.used == useCell p xs c.g c.e &&
  (!c.used || decide (p.minT ≤ c.nt ∧ p.minC ≤ c.nc))

def cellOK (p : Plan) (xs : List History) (c : Step) : Bool :=
  if c.code = 0 then
    EventKernel.accepts (pairsFor p xs c.g c.e) c.g (c.g+c.e) (c.g-1)
      p.later c.nt c.nc c.a c.b (c.num*p.scale) c.den
  else c.num == 0 && c.den == 0 && c.a == 0 && c.b == 0

def selected (cs : List Step) (e : Int) := cs.filter (fun c => c.e == e && c.used)

def combine (cs : List Step) (e : Int) : List EventKernel.Cell :=
  (selected cs e).map (fun c => ⟨c.g,c.nt,c.num,c.den⟩)

def effectShape (p : Plan) (cs : List Step) (z : Effect) : Bool :=
  let gs := (selected cs z.e).map Step.g
  z.cohorts == gs && (if z.e = -1 then z.code == 1 && gs.isEmpty else
    if gs.isEmpty then z.code == 5 && !p.full else z.code == 0)

def effectOK (cs : List Step) (z : Effect) : Bool :=
  if z.code = 0 then
    EventKernel.aggregateAccepts (combine cs z.e) z.weight z.num z.den
  else z.num == 0 && z.den == 0 && z.weight == 0

def layout (p : Plan) (xs : List History) (cs : List Step) (zs : List Effect) : Bool :=
  (cs.map (fun c => (c.e,c.g))) == (p.es.flatMap fun e => (groups p xs).map (fun g => (e,g))) &&
  zs.map Effect.e == p.es && cs.all (cellShape p xs) && zs.all (effectShape p cs)

def accepts (p : Plan) (xs : List History) (cs : List Step) (zs : List Effect) : Bool :=
  requires p xs && layout p xs cs zs && cs.all (cellOK p xs) && zs.all (effectOK cs)

structure Ensures (p : Plan) (xs : List History) (cs : List Step) (zs : List Effect) : Prop where
  inputs : requires p xs = true
  design : layout p xs cs zs = true
  steps : ∀ c ∈ cs, c.code = 0 →
    EventKernel.Ensures (pairsFor p xs c.g c.e) c.g (c.g+c.e) (c.g-1)
      p.later c.nt c.nc c.a c.b (c.num*p.scale) c.den
  effects : ∀ z ∈ zs, z.code = 0 →
    EventKernel.AggregateEnsures (combine cs z.e) z.weight z.num z.den
  noPlaceholder : ∀ z ∈ zs, z.code ≠ 0 → z.den = 0 ∧ z.weight = 0

theorem sound (p : Plan) (xs : List History) (cs : List Step) (zs : List Effect)
    (h : accepts p xs cs zs = true) : Ensures p xs cs zs := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.1.1,h.1.1.2,?_,?_,?_⟩
  · intro c hc ok
    have ev := h.1.2 c hc
    rw [cellOK, if_pos ok] at ev
    exact EventKernel.sound _ _ _ _ _ _ _ _ _ _ _ ev
  · intro z hz ok
    have ev := h.2 z hz
    rw [effectOK, if_pos ok] at ev
    exact EventKernel.aggregateSound _ _ _ _ ev
  · intro z hz ne
    have ev := h.2 z hz
    simp [effectOK,ne] at ev
    exact ⟨ev.1.2,ev.2⟩

#print axioms sound
end EventProgram
