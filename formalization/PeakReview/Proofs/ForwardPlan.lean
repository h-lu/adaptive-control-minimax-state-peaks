module

public import PeakReview.Proofs.LaterPlan

/-! The terminal stages reduce to the original nine-coordinate contraction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

open Plane Check

variable {N d k r g m u l A B E : ℤ} {a b c e q w s t : ℝ} {X Y Z U V : ZI}
  {P Q T : Ray} {v z x y f : Point} {pos : Bool}

open Terminal
variable {D : ℕ} {H : Later} {F G : ℝ}

namespace E7

local notation "N₀" => tScale
variable {J I : ZI} {i : Fin 32} {j : Fin 2} {p : Bool}

def projZ (z : Ray) (a b : ZI) := (projectionI N₀ a b z N₀).lo
def projV (v : Ray) (a b q : ZI) := (projectionI N₀ a b v q.hi).lo
def vCut (d : ℕ) (z v : Ray) (a b : ZI) (g : ℤ) : Ray :=
  let top := N₀+z.x.hi+z.y.hi
  let bound := if d=2 then N₀+roundUp ((N₀-a.lo/2)*z.x.hi+(N₀-b.lo/2)*z.y.hi) N₀-3*g/2
    else N₀+roundUp ((N₀-a.lo)*z.x.hi+(N₀-b.lo)*z.y.hi) N₀-g
  ⟨capI v.x bound,capI v.y top,v.pos⟩

def advance (d : ℕ) (z v x : Ray) (a b q : ZI) : Option (Cell 9) := do
  let g := projZ z a b
  guard (g ≤ N₀)
  let v' := vCut d z v a b g
  guard (rayOK v')
  let w : Base := ⟨d,z,v',a,b,g⟩
  Stage.next ⟨w,q,projV v' a b q⟩ x

def project (d : ℕ) (z v x : Ray) (a b q : ZI) : Option (Cell 9) := do
  let x := minNormI x q.lo
  guard (rayOK x)
  let q2 := roundUp (q.hi*q.hi) N₀
  let (z,a,b) ← contractI N₀ z a b N₀
  let (v,a,b) ← contractI N₀ v a b q.hi
  let (x,a,b) ← contractI N₀ x a b q2
  advance d z v x a b q

def run (d : ℕ) (z v x : Ray) (a b q : ZI) : Option (Cell 9) := do
  let (z,v,q) ← termStart d z v q
  project d z v x a b q

def initZ (i : Fin 32) (c : Cell 9) : Ray := ⟨c 0,c 1,posBit i.val 2⟩
def initV (i : Fin 32) (c : Cell 9) : Ray := ⟨c 2,c 3,posBit i.val 1⟩
def initX (i : Fin 32) (c : Cell 9) : Ray := ⟨c 4,c 5,posBit i.val 0⟩

theorem agree (i : Fin 32) (c : Cell 9) :
    termContract i c =
      run (i.val/8) (initZ i c) (initV i c) (initX i c) (c 6) (c 7) (c 8) := by
  dsimp (config := {instances := true}) only [termContract,run,project,advance,vCut,projZ,projV,initZ,initV,initX,
    Stage.next,Stage.final,Stage.one,Stage.vz,Stage.width₁,Stage.width₂,Stage.projX,
    Stage.q2,Stage.firstCap,Stage.capX,Last.finish,Last.backward,Last.test,
    Last.F₁,Last.F₂,Last.F₃,Last.G₁,Last.G₂,Last.G₃,Last.both,Last.hr,Last.star,
    Last.free,Last.second,Last.useLine,line,Last.two,Last.xz,Last.xv,Last.yhi,
    Panel.first,Panel.second,Panel.star,Panel.rawF,Panel.rawS,Panel.rawP,Panel.vals,
    Panel.slab,Base.m,Base.mr,Base.n₂,Base.A,Base.B,Base.top,Bool.not_false,Bool.not_true]
  rfl

