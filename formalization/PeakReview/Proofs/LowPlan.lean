module

public import PeakReview.Proofs.BaseSigns
public import PeakReview.Proofs.TwoEnds

/-! The exact tests on a low-slope leaf, with names for intermediate rational bounds. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof


namespace Plane


namespace Coeff



namespace Low

structure Box where
  ext : Bool
  c : QBox 5

namespace Box

variable (B : Box)
def D := (lowParams B.ext).1
def q := (lowParams B.ext).2.1
def T := 2+2*B.D
def C := 2+2*B.q
def cap := 1+B.D*B.T
def R := B.D*B.cap
def m := (B.c 0).lo
def M := (B.c 0).hi
def n := (B.c 1).lo
def N := (B.c 1).hi
def s₀ := (B.c 2).lo
def S₀ := (B.c 2).hi
def t₀ := (B.c 3).lo
def H₀ := (B.c 3).hi
def a := (B.c 4).lo
def A := (B.c 4).hi
def u := min B.q (max 0 (B.m-B.D)/B.D^2)
def v := min B.q (max 0 (B.n-B.D)/B.D^2)
def L := twoEnds B.M B.N B.a 1 B.u (B.cap-1)
def ξ := max 0 (B.m+B.n-2*B.D-(1-B.a)*(B.R-B.m)/B.a)
def G := if 0 < B.ξ then (B.R-B.n)/(B.R-B.n+B.ξ) else 1
def J := twoEnds B.N B.M 0 B.G B.v (B.cap-1)
def I := 1+B.L-2*B.a*B.m
def S := min B.S₀ B.I
def H := min B.H₀ (1+B.J)
def goal := B.C/B.A-B.q
def s := max B.s₀ (B.goal-B.H)
def t := max B.t₀ (B.goal-B.S)
def w := min B.q (max 0 (B.s-1)/B.D)
def k₀ := min (min B.H (B.T-B.a*B.s)) (min (B.H/(B.a+B.u)) (B.H/(B.a+B.w)))
def k := if 0 < B.n then min B.k₀ (min (B.H*(1+B.M)/B.n) (B.H*(1+B.L-B.s)/(2*B.n))) else B.k₀
def r₀ := if 0 < B.t then min (2*B.A) ((B.q+B.T)/B.t) else 2*B.A
def r := if 0 < B.t ∧ 0 < B.m ∧ 0 < B.n then
    min B.r₀ (B.q/B.t+(1+B.J-B.t)*(1/B.n+B.S/(B.t*B.m))/2) else B.r₀
def c₀ := 2*B.a-1-B.r
def raw := B.k-min (B.c₀*B.s) (B.c₀*B.S)
def offset := B.H*B.I/(2*B.n)
def slope := B.r+B.H/(2*B.n)
def extra := max 0 (B.r/B.a-1)*max 0 (B.k-B.a*B.s)
def slab := B.slope*B.S+B.offset+B.extra
def val := if 0 < B.c₀ then min (min B.raw B.slab)
    ((B.slope*B.k+B.c₀*B.offset)/(B.slope+B.c₀)) else min B.raw B.slab
def bound := 1/5+(1+B.L-B.s)*B.H/(2*B.n)
def last := quadraticQ (203/250+B.bound+53/100*B.S) (B.m*B.t/B.N) 1

def accept : Option LowClose :=
  if B.ext = false ∧ 6/5 ≤ min B.m B.n ∧ max B.M B.N ≤ 5/4 ∧ 49/50 ≤ B.a ∧ 33/10 ≤ B.t₀
    then some .corner
  else if B.S < B.s₀ ∨ B.H < B.t₀ ∨ B.S+B.H ≤ B.goal then some .domain
  else if B.k+B.S ≤ B.goal then some .sum
  else if B.raw ≤ B.goal then some .slope
  else if B.k+(1-2*B.a)*B.s+B.r*B.k/B.a ≤ B.goal then some .kink
  else if B.n ≤ 0 then none
  else if B.slab ≤ B.goal then some .slab
  else if B.val ≤ B.goal then some .crossing
  else if B.ext = false ∨ B.goal+1/5 < B.val then none
  else if min B.m B.s ≤ 0 ∨ 7/5 < B.S ∨ B.t < 3 ∨ 4 < B.H ∨ B.m*B.t < B.S*B.N ∨
      (8/25)*min B.m B.n < 1+B.J-B.t ∨ B.a < B.r ∨ B.goal < B.slab-(2*B.a-1)*B.s
    then none
  else if 2233/500 < B.bound then none
  else if 7/2 < B.last then none
  else some .correction

theorem agree : lowLeaf B.ext B.c = B.accept := by
  unfold lowLeaf
  rw [show lowParams B.ext = (B.D,B.q,(lowParams B.ext).2.2) from rfl,
      show B.c 0 = ⟨B.m,B.M⟩ from rfl,show B.c 1 = ⟨B.n,B.N⟩ from rfl,
      show B.c 2 = ⟨B.s₀,B.S₀⟩ from rfl,show B.c 3 = ⟨B.t₀,B.H₀⟩ from rfl,
      show B.c 4 = ⟨B.a,B.A⟩ from rfl]
  rfl
end Box

