module

public import PeakReview.Proofs.GridReverse

/-! The full terminal contraction, retaining all intermediate bounds in their original sampling order. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def termContract (i : Fin 32) (c : Frame 9) : Option (Frame 9) := do
  let N := tScale
  let d := i.val / 8
  let (z,v,q) ← termStart d ⟨c 0,c 1,posBit i.val 2⟩ ⟨c 2,c 3,posBit i.val 1⟩ (c 8)
  let x := minNormI ⟨c 4,c 5,posBit i.val 0⟩ q.lo
  guard (rayOK x)
  let q2 := roundUp (q.hi ⊠ q.hi) N
  let (z,a,b) ← contractI N z (c 6) (c 7) N
  let (v,a,b) ← contractI N v a b q.hi
  let (x,a,b) ← contractI N x a b q2
  let A := N ⊟ a.lo ⊘ 2
  let B := N ⊟ b.lo ⊘ 2
  let g := (projectionI N a b z N).lo
  guard (g ≼ N)
  let top := N ⊞ z.x.hi ⊞ z.y.hi
  let bound := if d = 2 then N ⊞ roundUp (A ⊠ z.x.hi ⊞ B ⊠ z.y.hi) N ⊟ 3 ⊠ g ⊘ 2
    else N ⊞ roundUp ((N ⊟ a.lo) ⊠ z.x.hi ⊞ (N ⊟ b.lo) ⊠ z.y.hi) N ⊟ g
  let v : Beam := ⟨capI v.x bound, capI v.y top,v.pos⟩
  guard (rayOK v)
  let m := Z.low N (roundUp (top ⊟ v.x.lo) 2)
  let n₂ := Z.low N (roundUp (top ⊟ v.y.lo) 2)
  let r := (projectionI N a b v q.hi).lo
  guard (g ≼ m ∧ 0 ≼ n₂ ∧ r ≼ q.hi)
  let vz := tightenI 1 v z a b q.hi m (crossI N v z)
  guard (ordered vz)
  let det := absI vz
  let mr := m ⊟ g ⊘ 2
  let R := slabBound N 1 v z det.hi m N N
  let L := slabBound N 1 v z det.hi n₂ N N
  let P₀ := slabBound N 1 v z det.hi mr A B
  let one := fromSlabI false N v z det v.x v.y a.lo b.lo g
  guard (d = 2 ∨ 0 ≼ one.pairSum)
  let R := if d = 2 then olderI v z det.hi v.x.lo g N N R false else Z.low R one.r
  let L := if d = 2 then olderI v z det.hi v.y.lo 0 N N L false else Z.low L one.s
  let P₁ := if d = 2 then olderI v z det.hi v.x.lo g A B P₀ true else Z.low P₀ one.half
  let xx := if d = 2 then x.x else capI x.x (q.hi ⊟ r ⊞ one.bias)
  let x : Beam := ⟨capI xx (Z.low (P₁ ⊞ q.hi ⊟ 3 ⊠ r ⊘ 2) (R ⊞ q.hi ⊟ 2 ⊠ r)),capI x.y (L ⊞ q.hi),x.pos⟩
  guard (rayOK x)
  let h := Z.low q.hi (roundUp (R ⊞ q.hi ⊟ x.x.lo) 2)
  let j := Z.low q.hi (roundUp (L ⊞ q.hi ⊟ x.y.lo) 2)
  let s := (projectionI N a b x q2).lo
  guard (r ≼ h ∧ 0 ≼ j ∧ s ≼ q2)
  let xz := tightenI 1 x z a b q2 m (crossI N x z)
  let xv := tightenI 1 x v a b q2 h (crossI N x v)
  guard (ordered xz && ordered xv)
  let e := absI xz
  let y := (absI xv).hi
  let hr := h ⊟ r ⊘ 2
  let p := slabBound N 1 x z e.hi mr A B
  let u := slabBound N 1 x z e.hi m N N
  let l := slabBound N 1 x z e.hi n₂ N N
  let F := Z.low p (slabBound N 1 x v y hr A B)
  let G := Z.low l (slabBound N 1 x v y j N N)
  let ok := termPass a b q.lo s
  guard (!ok F G)
  let two := fromSlabI false N x z e v.x v.y a.lo b.lo g
  let p := if d = 2 then olderI x z e.hi v.x.lo g A B p true else Z.low p two.half
  let u := if d = 2 then olderI x z e.hi v.x.lo g N N u false else Z.low u two.r
  let l := if d = 2 then olderI x z e.hi v.y.lo 0 N N l false else Z.low l two.s
  let both := fun f h₀ m₀ => if 0 ≺ det.lo then Z.low f
    (roundUp (e.hi ⊠ h₀ ⊞ y ⊠ m₀) det.lo) else f
  let F := both (Z.low F p) hr mr
  let G := both (Z.low G l) j n₂
  guard (!ok F G)
  let line := fun f cap c₁ c₂ low pos =>
    directedI (axesI f x v y c₁ c₂ low pos) xz vz y cap low pos
  let second := line l n₂ N N (x.y.lo ⊟ q.hi)
  let G := Z.low G (second true ⊞ second false)
  guard (!ok F G)
  let first := fun pos => line p mr A B (x.x.lo ⊟ q.hi ⊞ 3 ⊠ r ⊘ 2) pos ⊞ line u m N N (x.x.lo ⊟ q.hi ⊞ r) (!pos)
  let F := Z.low F (Z.high (first true) (first false))
  guard (!ok F G)
  reverseCuts z v x a b q s F G q2 h m


attribute [-simp] Z.le_bool Z.lt_bool in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem term_val (i : Fin 32) (c : Frame 9) :
    (termContract i c).map cell = StatePeaks.termContract i (cell c) := by
  dsimp only [termContract,StatePeaks.termContract]
  apply bind_step (start_val ..)
  rintro ⟨z,v,q⟩
  dsimp only [startVal]
  apply branch
  · simp [cell]
  apply take_step
  all_goals try solve | rfl | simp [cell]
  intro z' a' b'
  apply take_step
  all_goals try solve | rfl | simp [cell]
  intro v' a'' b''
  apply take_step
  all_goals solve | rfl | simp [cell]

