module

public import PeakReview.Proofs.GridReverse

/-! Mixed roots, axial fallback, unbisected radius and projection timing. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace GridCalc

def mScale : Z := 1000000

def mixRoot (i : Fin 12) : Frame 6 :=
  let z := unitI (if i.val / 4 = 2 then mScale else 6 ⊠ mScale)
  let v := unitI (mScale ⊞ 2 ⊠ z.hi)
  ![z,z,v,v,unitI mScale,unitI mScale]

def mixPass (a b : Bar) (F G r q : Z) (g : Bar) : Bool :=
  let N := mScale
  let axial := if 0 ≺ b.lo then
    let c := F ⊟ 2 ⊠ g.lo ⊞ roundUp (2 ⊠ (N ⊟ b.lo) ⊠ (b.lo ⊞ g.hi)) b.lo
    decide (c ⊠ (if 0 ≼ c then a.hi else a.lo) ≼ (N ⊟ b.hi) ⊠ (q ⊞ 2 ⊠ (N ⊟ g.hi)))
    else false
  decide (a.hi ⊠ (F ⊟ r) ⊞ b.hi ⊠ G ≼ 2 ⊠ N ⊠ N ⊞ q ⊠ (2 ⊠ N ⊟ a.hi ⊟ b.hi)) || axial

def mixContract (i : Fin 12) (c : Frame 6) : Option (Frame 6) := do
  let N := mScale
  let mode := i.val / 4
  let z : Beam := ⟨c 0,c 1,posBit i.val 1⟩
  let v : Beam := ⟨c 2,c 3,posBit i.val 0⟩
  let z := if mode = 2 then z else minNormI z N
  let v := if mode = 2 then minSumI v (14 ⊠ N ⊘ 3) else minSumI (minNormI v (5 ⊠ N ⊘ 4)) (2 ⊠ N)
  guard (rayOK z && rayOK v)
  let q := if mode = 2 then Z.high (N ⊘ 2) (2 ⊠ N ⊠ N ⊘ (v.x.hi ⊞ v.y.hi ⊟ 2 ⊠ N)) else N ⊘ 2
  let (z,a,b) ← contractI N z (c 4) (c 5) N
  let (v,a,b) ← contractI N v a b (3 ⊠ N ⊘ 4)
  let g := projectionI N a b z N
  let r := projectionI N a b v (3 ⊠ N ⊘ 4)
  guard (g.lo ≼ N ∧ r.lo ≼ 3 ⊠ N ⊘ 4)
  let vmax := N ⊞ roundUp ((N ⊟ a.lo) ⊠ z.x.hi ⊞ (N ⊟ b.lo) ⊠ z.y.hi) N ⊟ g.lo
  let v : Beam := ⟨capI v.x vmax,capI v.y (N ⊞ z.x.hi ⊞ z.y.hi),v.pos⟩
  guard (rayOK v)
  let raw := tightenI N v z a b r.hi g.hi (crossI 1 v z)
  guard (ordered raw)
  let det := absI raw
  let B := fromSlabI true N v z det v.x v.y a.lo b.lo g.lo
  let G := slabBound N N v z det.hi N N N
  let R := Z.low G B.r
  guard (mode ≠ 1 ∨ 14 ⊠ N ≼ 3 ⊠ R)
  let q := Z.high q r.lo
  let q := if mode = 1 then Z.high q (2 ⊠ N ⊠ N ⊘ (R ⊟ 2 ⊠ N)) else q
  let F := Z.low (R ⊟ r.lo) (slabBound N N v z det.hi (N ⊟ g.lo ⊘ 2) (N ⊟ a.lo ⊘ 2) (N ⊟ b.lo ⊘ 2))
  let pass := fun f u => mixPass a b f u r.lo q g
  guard (!pass F G)
  let G := Z.low G B.s
  guard (!pass F G)
  guard (0 ≼ B.pairSum)
  let F := Z.low F B.half
  guard (!pass F G)
  guard (mode ≠ 0 ∨ pass (Z.low F B.bias) G = false)
  return ![z.x,z.y,v.x,v.y,a,b]

@[simp] theorem m_val : mScale.val = StatePeaks.mScale := by rw [mScale,Z.num1000000]; rfl

theorem mix_root_val (t : Fin 12) : cell (mixRoot t) = StatePeaks.mixRoot t := by
  funext j
  fin_cases j <;> simp [mixRoot,StatePeaks.mixRoot,cell]

attribute [-simp] Z.le_bool Z.lt_bool in
@[simp] theorem mix_pass_val (a b g : Bar) (F G r q : Z) : mixPass a b F G r q g =
    StatePeaks.mixPass a.val b.val F.val G.val r.val q.val g.val := by
  apply Bool.eq_iff_iff.mpr
  simp [mixPass,StatePeaks.mixPass]

attribute [-simp] Z.le_bool Z.lt_bool in
set_option maxHeartbeats 1600000 in
theorem mix_val (i : Fin 12) (c : Frame 6) :
    (mixContract i c).map cell = StatePeaks.mixContract i (cell c) := by
  dsimp only [mixContract,StatePeaks.mixContract]
  apply branch
  · simp [cell]
  apply take_step
  all_goals try solve | rfl | simp [cell]
  intro z a b
  apply take_step
  all_goals try solve | rfl | simp [cell]
  intro v a' b'
  repeat' (apply branch; · simp [cell])
  simp only [Option.pure_def,Option.map_some,Option.some.injEq]
  funext j
  fin_cases j <;> simp [cell]

