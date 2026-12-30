module

public import PeakReview.Proofs.FractionBox
public import PeakReview.Proofs.LowPlan

/-! Check all negative-slope guards on natural fractions, including the larger enclosure's final correction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

namespace FastBox

open Plane.Coeff

structure Lower where
  ext : Bool
  c : Rect 5

namespace Lower

variable (B : Lower)

def ref : Low.Box := ⟨B.ext, read B.c⟩

def D : Fr := if B.ext then 4/3 else 617/500
def q : Fr := if B.ext then 3/4 else 81/100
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
def u := min B.q (max 0 (B.m-B.D)/(B.D*B.D))
def v := min B.q (max 0 (B.n-B.D)/(B.D*B.D))
def L := ends B.M B.N B.a 1 B.u (B.cap-1)
def ξ := max 0 (B.m+B.n-2*B.D-(1-B.a)*(B.R-B.m)/B.a)
def G := if 0 < B.ξ then (B.R-B.n)/(B.R-B.n+B.ξ) else 1
def J := ends B.N B.M 0 B.G B.v (B.cap-1)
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
def last := quad (203/250+B.bound+53/100*B.S) (B.m*B.t/B.N) 1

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

@[simp] theorem D_val : B.D.val = B.ref.D := by
  cases B with
  | mk ext c => cases ext <;> simp [ref,D,Low.Box.D,lowParams]

@[simp] theorem q_val : B.q.val = B.ref.q := by
  cases B with
  | mk ext c => cases ext <;> simp [ref,q,Low.Box.q,lowParams]

@[simp] theorem T_val : B.T.val = B.ref.T := by
  simp [T,Low.Box.T]

@[simp] theorem C_val : B.C.val = B.ref.C := by
  simp [C,Low.Box.C]

@[simp] theorem cap_val : B.cap.val = B.ref.cap := by
  simp [cap,Low.Box.cap]

@[simp] theorem R_val : B.R.val = B.ref.R := by
  simp [R,Low.Box.R]

@[simp] theorem m_val : B.m.val = B.ref.m := rfl

@[simp] theorem M_val : B.M.val = B.ref.M := rfl

@[simp] theorem n_val : B.n.val = B.ref.n := rfl

@[simp] theorem N_val : B.N.val = B.ref.N := rfl

@[simp] theorem s₀_val : B.s₀.val = B.ref.s₀ := rfl

@[simp] theorem S₀_val : B.S₀.val = B.ref.S₀ := rfl

@[simp] theorem t₀_val : B.t₀.val = B.ref.t₀ := rfl

@[simp] theorem H₀_val : B.H₀.val = B.ref.H₀ := rfl

@[simp] theorem a_val : B.a.val = B.ref.a := rfl

@[simp] theorem A_val : B.A.val = B.ref.A := rfl

@[simp] theorem u_val : B.u.val = B.ref.u := by
  simp [u,Low.Box.u,sq]

@[simp] theorem v_val : B.v.val = B.ref.v := by
  simp [v,Low.Box.v,sq]

@[simp] theorem L_val : B.L.val = B.ref.L := by
  simp [L,Low.Box.L]

@[simp] theorem ξ_val : B.ξ.val = B.ref.ξ := by
  simp [ξ,Low.Box.ξ]

@[simp] theorem G_val : B.G.val = B.ref.G := by
  simp [G,Low.Box.G]

@[simp] theorem J_val : B.J.val = B.ref.J := by
  simp [J,Low.Box.J]

@[simp] theorem I_val : B.I.val = B.ref.I := by
  simp [I,Low.Box.I]

@[simp] theorem S_val : B.S.val = B.ref.S := by
  simp [S,Low.Box.S]

@[simp] theorem H_val : B.H.val = B.ref.H := by
  simp [H,Low.Box.H]

@[simp] theorem goal_val : B.goal.val = B.ref.goal := by
  simp [goal,Low.Box.goal]

@[simp] theorem s_val : B.s.val = B.ref.s := by
  simp [s,Low.Box.s]

@[simp] theorem t_val : B.t.val = B.ref.t := by
  simp [t,Low.Box.t]

@[simp] theorem w_val : B.w.val = B.ref.w := by
  simp [w,Low.Box.w]

@[simp] theorem k₀_val : B.k₀.val = B.ref.k₀ := by
  simp [k₀,Low.Box.k₀]

@[simp] theorem k_val : B.k.val = B.ref.k := by
  simp [k,Low.Box.k]

@[simp] theorem r₀_val : B.r₀.val = B.ref.r₀ := by
  simp [r₀,Low.Box.r₀]

@[simp] theorem r_val : B.r.val = B.ref.r := by
  simp [r,Low.Box.r]

@[simp] theorem c₀_val : B.c₀.val = B.ref.c₀ := by
  simp [c₀,Low.Box.c₀]

@[simp] theorem raw_val : B.raw.val = B.ref.raw := by
  simp [raw,Low.Box.raw]

@[simp] theorem offset_val : B.offset.val = B.ref.offset := by
  simp [offset,Low.Box.offset]

@[simp] theorem slope_val : B.slope.val = B.ref.slope := by
  simp [slope,Low.Box.slope]

@[simp] theorem extra_val : B.extra.val = B.ref.extra := by
  simp [extra,Low.Box.extra]

@[simp] theorem slab_val : B.slab.val = B.ref.slab := by
  simp [slab,Low.Box.slab]

@[simp] theorem val_val : B.val.val = B.ref.val := by
  simp [val,Low.Box.val]

@[simp] theorem bound_val : B.bound.val = B.ref.bound := by
  simp [bound,Low.Box.bound]

@[simp] theorem last_val : B.last.val = B.ref.last := by
  simp [last,Low.Box.last]

theorem correct : B.accept = lowLeaf B.ext (read B.c) := by
  rw [show lowLeaf B.ext (read B.c) = B.ref.accept from B.ref.agree]
  have he : B.ref.ext = B.ext := rfl
  simp [accept,Low.Box.accept,he]
