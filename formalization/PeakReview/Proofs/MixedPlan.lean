module

public import PeakReview.Proofs.MixedEntry
public import PeakReview.Proofs.MixPass
public import PeakReview.Proofs.GridPair

/-! The stages of the mixed contraction are definitionally equal to the frozen program. -/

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

variable {p : Mix} {D : ℕ} {i : Fin 12} {c₀ : Cell 6}

namespace E4

local notation "N₀" => mScale

def zStart (d : ℕ) (z : Ray) := if d=2 then z else minNormI z N₀
def vStart (d : ℕ) (v : Ray) :=
  if d=2 then minSumI v (14*N₀/3) else minSumI (minNormI v (5*N₀/4)) (2*N₀)

def qStart (d : ℕ) (v : Ray) :=
  if d=2 then max (N₀/2) (2*N₀*N₀/(v.x.hi+v.y.hi-2*N₀)) else N₀/2

structure Stage where
  d : ℕ
  z : Ray
  v : Ray
  a : ZI
  b : ZI
  g : ZI
  r : ZI
  q : ℤ

namespace Stage
variable (W : Stage)

def raw := tightenI N₀ W.v W.z W.a W.b W.r.hi W.g.hi (crossI 1 W.v W.z)
def det := absI W.raw
def bounds := fromSlabI true N₀ W.v W.z W.det W.v.x W.v.y W.a.lo W.b.lo W.g.lo
def G := slabBound N₀ N₀ W.v W.z W.det.hi N₀ N₀ N₀
def R := min W.G W.bounds.r
def q' := if W.d=1 then max (max W.q W.r.lo) (2*N₀*N₀/(W.R-2*N₀)) else max W.q W.r.lo
def F := min (W.R-W.r.lo)
  (slabBound N₀ N₀ W.v W.z W.det.hi (N₀-W.g.lo/2) (N₀-W.a.lo/2) (N₀-W.b.lo/2))
def pass (f u : ℤ) := mixPass W.a W.b f u W.r.lo W.q' W.g
def G' := min W.G W.bounds.s
def F' := min W.F W.bounds.half
def cell := cell6 W.z W.v W.a W.b

def finish : Option (Cell 6) := do
  guard (ordered W.raw)
  guard (W.d ≠ 1 ∨ 14*N₀ ≤ 3*W.R)
  guard (!W.pass W.F W.G)
  guard (!W.pass W.F W.G')
  guard (0 ≤ W.bounds.pairSum)
  guard (!W.pass W.F' W.G')
  guard (W.d ≠ 0 ∨ W.pass (min W.F' W.bounds.bias) W.G' = false)
  return W.cell

end Stage

def forward (d : ℕ) (z v : Ray) (a b : ZI) (q : ℤ) : Option (Cell 6) := do
  let g := projectionI N₀ a b z N₀
  let r := projectionI N₀ a b v (3*N₀/4)
  guard (g.lo ≤ N₀ ∧ r.lo ≤ 3*N₀/4)
  let vmax := N₀ + roundUp ((N₀-a.lo)*z.x.hi+(N₀-b.lo)*z.y.hi) N₀ - g.lo
  let v : Ray := ⟨capI v.x vmax,capI v.y (N₀+z.x.hi+z.y.hi),v.pos⟩
  guard (rayOK v)
  Stage.finish ⟨d,z,v,a,b,g,r,q⟩

def start (d : ℕ) (z v : Ray) (a b : ZI) : Option (Cell 6) := do
  let P := zStart d z
  let Q := vStart d v
  guard (rayOK P && rayOK Q)
  let q := qStart d Q
  let (z',a',b') ← contractI N₀ P a b N₀
  let (v',a'',b'') ← contractI N₀ Q a' b' (3*N₀/4)
  forward d z' v' a'' b'' q

def initZ (i : Fin 12) (c : Cell 6) : Ray := ⟨c 0,c 1,posBit i.val 1⟩
def initV (i : Fin 12) (c : Cell 6) : Ray := ⟨c 2,c 3,posBit i.val 0⟩

theorem agree (i : Fin 12) (c : Cell 6) :
    mixContract i c = start (i.val/4) (initZ i c) (initV i c) (c 4) (c 5) := by
  rfl

