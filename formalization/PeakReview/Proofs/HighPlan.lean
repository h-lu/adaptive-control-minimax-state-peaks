module

public import PeakReview.Proofs.HighCorner
public import PeakReview.Proofs.RadiusCost
public import PeakReview.Proofs.TwoEnds

/-! Intermediate values and early returns for the two passes of the high-slope checker. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof


namespace Plane


namespace Coeff



namespace High

structure Box where
  c : QBox 4

namespace Box

variable (B : Box)

def f := (B.c 0).lo
def F := (B.c 0).hi
def e := (B.c 1).lo
def E := (B.c 1).hi
def s := (B.c 2).lo
def S₀ := (B.c 2).hi
def t := (B.c 3).lo
def H₀ := (B.c 3).hi
def T : ℚ := 2+2*(4/3)
def P₀ : ℚ := 1+(4/3)*T
def S₁ := if 0 < B.f then min B.S₀ ((T-B.e*B.t)/B.f) else B.S₀
def H := if 0 < B.e then min B.H₀ ((T-B.f*B.s)/B.e) else B.H₀
def h := if 1 ≤ 2*B.e then 1/B.e-B.f else 0
def Z := phiQ (4/3*B.h)
def S := if 1 ≤ 2*B.e then min B.S₁ B.Z else
    if 1 ≤ 2*B.f then min B.S₁ (phiQ (4/3*(2-B.f))+4/3*P₀*(1-2*B.e)) else B.S₁
def before := if 1 ≤ 2*B.e then 4/3*B.Z else 4/3*P₀
def M₀ := if 0 < B.f then min B.before ((P₀-B.s)/(2*B.f)) else B.before
def N₀ := if 0 < B.e then min (4/3*P₀) ((P₀-B.s)/(2*B.e)) else 4/3*P₀
def zeta (M : ℚ) := B.h-(B.s-1)/M

abbrev PassState := Option (Option HighClose) × ℚ

def iterate (a : PassState) : ForInStep PassState :=
  let M := a.2
  if M ≤ 0 then .done (some (some .empty),M)
  else if B.zeta M < 0 then .done (some (some .empty),M)
  else if B.zeta M < 3/4 then .yield (none,min M (4/3+4/3*(4/3)*B.zeta M))
  else .yield (none,M)

def loop : PassState :=
  Id.run (forIn [:2] (none,B.M₀) fun _ a => pure (B.iterate a))

def shrinkN (M : ℚ) := if 1 < 2*B.e then min B.N₀ ((1+M-B.s)/(2*B.e-1)) else B.N₀
def x := 4/3*(1/B.e-B.f)
def better (M : ℚ) := min M (4/3*phiQ (4/3*(1/(2*B.e)-B.f)))

def j₀ (M : ℚ) := max 0 (max (B.s-1+min 0 ((2*B.f-1)*M)) (B.t-1-M))
def j (M : ℚ) := if 1 ≤ 2*B.f then max (B.j₀ M)
    ((B.s-1+(2*B.f-1)*(B.t-1))/(2*B.f)) else B.j₀ M
def u (M : ℚ) := min (3/4) (max 0 (B.j M-4/3)/(4/3)^2)
def z (M : ℚ) := M-min (B.u M*B.j M) (B.u M*M/(1+B.u M))
def rate (M N : ℚ) := min (B.s/M) (B.t/N)
def w := min (3/4) (max 0 (B.t-1)/(4/3))
def L₀ (M N : ℚ) := max (max 0 (B.rate M N*(B.t-1)))
    (max (B.s*(B.s+B.t-2-2*(1-B.e)*N)/(2*M)) (min (B.t*B.w) (B.s*B.w/(1+B.w))))
def b (M N : ℚ) := if B.z M < B.t-1 then N else B.j M
def L (M N : ℚ) := if 0 < B.b M N then
    max (B.L₀ M N) (B.t*(B.b M N+B.t-1-B.z M)/(2*B.b M N)) else B.L₀ M N
def g := 3/4+B.F*B.S
def y := B.e*B.t
def Y := B.E*B.H
def val (loss : ℚ) := min T (B.S+B.H-loss)
def upper := if 0 < B.t then min B.E (B.g/B.t) else B.E
def quadratic (cap : ℚ) := min (cap*(B.g-B.y))
    (min (quadraticQ B.g B.S cap) (quadraticQ (B.g+B.Y) (2*B.s) cap))
def tight (cap : ℚ) := if 0 < B.s ∧ B.g ≤ 2*B.y+B.Y then
    min (B.quadratic cap) ((B.g-B.y)*(B.y+B.Y)/(2*B.s)) else B.quadratic cap
def pass (loss cap : ℚ) : Bool :=
  decide (B.F*B.g+B.E*(3/4+B.S)+(1-B.F)*min B.g B.Y-B.e*loss ≤ 2+2*(3/4) ∨
    B.tight cap+B.E*(3/4+B.val loss) ≤ 2+2*(3/4))
def μ := (B.s-1)/B.h
def aligned (M N : ℚ) := max (B.L M N) (B.rate M N*(2*B.f*B.μ+B.s-2-B.H)/2)
def opposite := min B.F (B.Z/(B.s*B.μ))

def last (M N : ℚ) : Option HighClose :=
  if B.g < B.y then some .large
  else if B.S ≤ 1 then some .small
  else if 249/250 ≤ min B.f B.e then some .corner
  else if B.pass (B.L M N) B.F then some .direct
  else if 1 ≤ 2*B.e ∧ 1 < B.s ∧ 0 < B.h then
    if B.pass (B.aligned M N) B.F && B.pass (B.L M N) B.opposite then some .signed else none
  else none

def finish (M N : ℚ) : Option HighClose :=
  if N < B.j M then some .empty
  else if 3/4+B.f*B.s ≤ B.Y then
    if 2 < B.E*B.val (B.L M N)-(2-B.E)*max (3/4) (B.y-B.F*B.S) ∨
      2*(2+2*(3/4)) < (B.E+B.upper)*(3/4+B.val (B.L M N)) then none
    else B.last M N
  else B.last M N

def padded (M N : ℚ) := B.finish (max M (1/1000000)) (max N (1/1000000))

def tail (M : ℚ) : Option HighClose :=
  let N := B.shrinkN M
  if M < 0 ∨ N < 0 then some .empty
  else if 1 ≤ 2*B.f ∧ 1 ≤ 3*B.e ∧ 2*B.e < 1 then
    if B.x ≤ 3 ∧ phiQ B.x < B.s ∧ 1+(1-B.f)*M+(1/2-B.e)*N < B.s then B.padded (B.better M) N
    else B.padded M N
  else B.padded M N

def accept : Option HighClose := Id.run do
  if T < B.f*B.s+B.e*B.t then return some .old
  if B.S < B.s ∨ B.H < B.t then return some .state
  let mut M := B.M₀
  if 1 ≤ 2*B.e ∧ 1 < B.s then
    for _ in [0:2] do
      if M ≤ 0 then return some .empty
      if B.zeta M < 0 then return some .empty
      if B.zeta M < 3/4 then M := min M (4/3+4/3*(4/3)*B.zeta M)
  return B.tail M

theorem agree : highLeaf B.c = B.accept := by
  unfold highLeaf
  rw [show B.c 0 = ⟨B.f,B.F⟩ from rfl,show B.c 1 = ⟨B.e,B.E⟩ from rfl,
      show B.c 2 = ⟨B.s,B.S₀⟩ from rfl,show B.c 3 = ⟨B.t,B.H₀⟩ from rfl]
  dsimp (config := { instances := true }) only [Id.run,Bind.bind,Pure.pure,Id.instMonad,accept,tail,padded,finish,last,
    pass,tight,quadratic,aligned,opposite,val,upper,g,y,Y,μ,L,L₀,rate,b,z,w,u,j,j₀,shrinkN,x,
    better,zeta,M₀,N₀,before,S,S₁,H,Z,h,P₀,T]

