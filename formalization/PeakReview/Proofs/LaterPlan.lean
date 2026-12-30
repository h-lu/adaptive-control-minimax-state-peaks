module

public import PeakReview.Proofs.PanelBounds

/-! Saving the V,Z determinant before the X cuts and comparing four consecutive upper bounds. -/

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

structure Stage where
  w : Base
  q : ZI
  r : ℤ

namespace Stage
variable (S : Stage)

def q2 := roundUp (S.q.hi*S.q.hi) N₀
def vz := tightenI 1 S.w.v S.w.z S.w.a S.w.b S.q.hi S.w.m (crossI N₀ S.w.v S.w.z)
def one : Panel := ⟨S.w,S.w.v,absI S.vz⟩

def firstCap (P : Ray) := if S.w.d=2 then P.x else capI P.x (S.q.hi-S.r+S.one.vals.bias)
def capX (P : Ray) : Ray :=
  ⟨capI (S.firstCap P) (min (S.one.star+S.q.hi-3*S.r/2) (S.one.first+S.q.hi-2*S.r)),
   capI P.y (S.one.second+S.q.hi),P.pos⟩
def width₁ (P : Ray) := min S.q.hi (roundUp (S.one.first+S.q.hi-P.x.lo) 2)
def width₂ (P : Ray) := min S.q.hi (roundUp (S.one.second+S.q.hi-P.y.lo) 2)
def projX (P : Ray) := (projectionI N₀ S.w.a S.w.b P S.q2).lo
end Stage

structure Last where
  S : Stage
  x : Ray
  h : ℤ
  j : ℤ
  s : ℤ

namespace Last
variable (U : Last)

def xz := tightenI 1 U.x U.S.w.z U.S.w.a U.S.w.b U.S.q2 U.S.w.m (crossI N₀ U.x U.S.w.z)
def xv := tightenI 1 U.x U.S.w.v U.S.w.a U.S.w.b U.S.q2 U.h (crossI N₀ U.x U.S.w.v)
def two : Panel := ⟨U.S.w,U.x,absI U.xz⟩
def yhi := (absI U.xv).hi
def hr := U.h-U.S.r/2
def F₁ := min U.two.rawP (slabBound N₀ 1 U.x U.S.w.v U.yhi U.hr U.S.w.A U.S.w.B)
def G₁ := min U.two.rawS (slabBound N₀ 1 U.x U.S.w.v U.yhi U.j N₀ N₀)

def both (f h m : ℤ) := if 0 < U.S.one.det.lo then
    min f (roundUp (U.two.det.hi*h+U.yhi*m) U.S.one.det.lo) else f

def F₂ := U.both (min U.F₁ U.two.star) U.hr U.S.w.mr
def G₂ := U.both (min U.G₁ U.two.second) U.j U.S.w.n₂
def useLine := line U.x U.S.w.v U.xz U.S.vz U.yhi
def second := U.useLine U.two.second U.S.w.n₂ N₀ N₀ (U.x.y.lo-U.S.q.hi)
def G₃ := min U.G₂ (U.second true+U.second false)
def star := U.useLine U.two.star U.S.w.mr U.S.w.A U.S.w.B (U.x.x.lo-U.S.q.hi+3*U.S.r/2)
def free := U.useLine U.two.first U.S.w.m N₀ N₀ (U.x.x.lo-U.S.q.hi+U.S.r)
def F₃ := min U.F₂ (max (U.star true+U.free false) (U.star false+U.free true))
def test := termPass U.S.w.a U.S.w.b U.S.q.lo U.s
def backward := reverseCuts U.S.w.z U.S.w.v U.x U.S.w.a U.S.w.b U.S.q
    U.s U.F₃ U.G₃ U.S.q2 U.h U.S.w.m

def finish : Option (Cell 9) := do
  guard (U.S.r ≤ U.h ∧ 0 ≤ U.j ∧ U.s ≤ U.S.q2)
  guard (ordered U.xz && ordered U.xv)
  guard (!U.test U.F₁ U.G₁)
  guard (!U.test U.F₂ U.G₂)
  guard (!U.test U.F₂ U.G₃)
  guard (!U.test U.F₃ U.G₃)
  U.backward
end Last

namespace Stage
variable (S : Stage)
def final (P : Ray) : Last := ⟨S,P,S.width₁ P,S.width₂ P,S.projX P⟩

def next (P : Ray) : Option (Cell 9) := do
  guard (S.w.g ≤ S.w.m ∧ 0 ≤ S.w.n₂ ∧ S.r ≤ S.q.hi)
  guard (ordered S.vz)
  guard (S.w.d=2 ∨ 0 ≤ S.one.vals.pairSum)
  let x := S.capX P
  guard (rayOK x)
  (S.final x).finish

end Stage

