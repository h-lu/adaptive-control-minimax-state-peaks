module

public import PeakReview.Proofs.GridProj

/-! Domain cuts, directed support bounds and the rounded acceptance comparison of the terminal grid. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

abbrev Frame (n : ℕ) := Fin n → Bar
def cell (c : Frame n) : Cell n := fun i => (c i).val

def tScale : Z := 1048576

def termRoot (i : Fin 32) : Frame 9 :=
  let N := tScale
  let d := i.val / 8
  let z := unitI (if d = 0 then N else if d = 2 then roundUp (12 ⊠ N) 5 else 2 ⊠ N)
  let q : Bar := if d = 3 then ⟨N ⊘ 4,N ⊘ 2⟩ else ⟨N ⊘ 2,3 ⊠ N ⊘ 4⟩
  let v := unitI (N ⊞ 2 ⊠ z.hi)
  let x := unitI (2 ⊠ v.hi ⊞ q.hi)
  ![z,z,v,v,x,x,unitI N,unitI N,q]

def directedI (f : Z) (num den : Bar) (det cap low : Z) (pos : Bool) : Z :=
  let j := signedI (decide (0 ≼ den.hi)) den
  let m := signedI (!pos) (signedI (decide (0 ≼ den.hi)) num)
  if j.lo ≼ 0 ∨ m.lo ≺ 0 then f else
    let s := det ⊠ cap ⊟ low ⊠ (if 0 ≼ low then m.lo else m.hi)
    Z.high (∼ᶻ50 ⊠ tScale) (Z.low f (roundUp s (if 0 ≼ s then j.lo else j.hi)))

def axesI (f : Z) (x v : Beam) (det A B low : Z) (pos : Bool) : Z :=
  let g := directedI f x.x v.x det B low pos
  directedI g (signedI (x.pos == v.pos) x.y) v.y det A low pos

def olderI (x z : Beam) (det w g A B start : Z) (paired : Bool) : Z :=
  let u := x.x.hi ⊞ x.y.hi
  let p := if paired then roundUp (A ⊠ x.x.hi ⊞ B ⊠ x.y.hi) tScale else u
  let l := w ⊟ tScale ⊞ g
  let sum := fun s => axesI p x z det A B (l ⊞ if paired then g ⊘ 2 else 0) s ⊞ axesI u x z det tScale tScale l (!s)
  Z.low start (if paired then Z.high (sum true) (sum false) else sum true)

def limitRay (v : Beam) (m : Z) : Beam := ⟨capI v.x m, capI v.y m, v.pos⟩

def termStart (mode : ℕ) (z v : Beam) (q : Bar) : Option (Beam × Beam × Bar) := do
  let N := tScale
  if mode = 2 then
    let lo := Z.high z.x.lo z.y.lo
    let hi := Z.high z.x.hi z.y.hi
    guard (0 ≺ hi)
    let q := if 0 ≺ lo then raiseI q (2 ⊠ N ⊟ roundUp (3 ⊠ N ⊠ N) lo) else q
    let q := raiseI q (N ⊠ N ⊘ hi)
    guard (ordered q)
    let z := minNormI (limitRay z (roundUp (3 ⊠ N ⊠ N) (2 ⊠ N ⊟ q.hi))) (N ⊠ N ⊘ q.hi)
    let v := minNormI v N
    guard (rayOK z && rayOK v)
    return (z,v,q)
  else
    let bound := if mode = 1 then 2 ⊠ N else 2 ⊠ N ⊞ 2 ⊠ N ⊠ N ⊘ q.hi
    let z := if mode = 1 then minNormI (limitRay z (roundUp (N ⊠ N) q.lo)) N else z
    guard (rayOK z && decide (bound ≼ v.x.hi ⊞ v.y.hi))
    let lo := Z.high z.x.lo z.y.lo
    let q := if mode = 1 then
        (if 0 ≺ lo then capI q (roundUp (N ⊠ N) lo) else q)
      else raiseI q (2 ⊠ N ⊠ N ⊘ (v.x.hi ⊞ v.y.hi ⊟ 2 ⊠ N))
    let v := minNormI (minSumI v bound) (N ⊞ q.lo ⊘ 2)
    let q := capI q (2 ⊠ (Z.high v.x.hi v.y.hi ⊟ N))
    guard (rayOK v && ordered q)
    return (z,v,q)

def termPass (a b : Bar) (q s F G : Z) : Bool :=
  let N := tScale
  decide (2 ⊠ F ≺ s ∨ G ≺ 0 ∨ a.hi ⊠ (2 ⊠ F ⊟ 3 ⊠ s) ⊞ 2 ⊠ b.hi ⊠ G ≼
    2 ⊠ (q ⊠ (2 ⊠ N ⊠ N ⊞ (2 ⊠ N ⊟ a.hi ⊟ b.hi) ⊠ q) ⊘ N))

variable (r g w A B N low det F : Z) (i j a b q : Bar) (x v z : Beam) (pos : Bool)

@[simp] theorem t_val : tScale.val = StatePeaks.tScale := by rw [tScale,Z.num1048576];rfl
@[simp] theorem beam_if (P : Prop) [Decidable P] (x y : Beam) :
    (if P then x else y).val = if P then x.val else y.val := apply_ite Beam.val _ _ _

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem directed_val :
    (directedI F i j det A low pos).val =
    StatePeaks.directedI F.val i.val j.val det.val A.val low.val pos := by
  simp [directedI,StatePeaks.directedI]

@[simp] theorem axes_val : (axesI F x z det A B low pos).val =
    StatePeaks.axesI F.val x.val z.val det.val A.val B.val low.val pos := by
  simp [axesI,StatePeaks.axesI]

@[simp] theorem older_val : (olderI x z det w g A B F pos).val =
    StatePeaks.olderI x.val z.val det.val w.val g.val A.val B.val F.val pos := by
  simp [olderI,StatePeaks.olderI]

@[simp] theorem limit_val : (limitRay v N).val = StatePeaks.limitRay v.val N.val := by
  simp [limitRay,StatePeaks.limitRay]

def startVal (t : Beam × Beam × Bar) := (t.1.val,t.2.1.val,t.2.2.val)

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem start_val (d : ℕ) : (termStart d z v q).map startVal =
    StatePeaks.termStart d z.val v.val q.val := by
  simp [termStart,StatePeaks.termStart,startVal,Option.pure_def]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem pass_val : termPass a b r g A B =
    StatePeaks.termPass a.val b.val r.val g.val A.val B.val := by
  apply Bool.eq_iff_iff.mpr
  simp [termPass,StatePeaks.termPass]

theorem root_val (t : Fin 32) : cell (termRoot t) = StatePeaks.termRoot t := by
  funext j
  fin_cases j <;> simp [termRoot,StatePeaks.termRoot,cell]

