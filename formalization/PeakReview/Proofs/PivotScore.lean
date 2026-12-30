module

public import PeakReview.Proofs.SaturateNegative
public import PeakReview.Proofs.PivotEntry

/-! The six affine increments for the clipped-ratio test, with the split on the last row. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Pivot

open Scalar Scalar.Pair

variable {d : Pair} {c : PivotCase} {side : ℤ} {ep : EndCase} {p k a b r u : ℝ}

def proj (c : PivotCase) (side : ℤ) (b : ℝ) : ℝ :=
  match c with
  | .onePlusL => -1
  | .oneMinusL => 0
  | .twoPlusS | .twoPlusL => -2
  | .twoMinusL => 0
  | .twoMinusS => if 0 < side then 2*(1-b) else 0

def ang (c : PivotCase) (b u : ℝ) := if c = .twoMinusL then -b*(1-u) else 0

def signL (c : PivotCase) : ℝ := if c.plus then 1 else -1

def scalar (a b r cost l j t p k h m e f w y : ℝ) :=
  let L := (h*f-m*e)*r+(a*f-b*e)*w+(b*h-a*m)*y
  let θ := h+m*k+w*p
  let ps := a*θ+b*(e+f*k+y*p)
  4*(2+l*L)-2*(f-cost-m*k-w*p)+j*ps+t*(1+θ)

def score (c : PivotCase) (side : ℤ) (d : Pair) (p k : ℝ) :=
  scalar d.a d.b d.r (d.cost c.first) (signL c) (proj c side d.b) (ang c d.b |d.r|) p k
    d.h d.m d.e d.f d.w d.y

def rate (d : Pair) (c : PivotCase) := d.h+d.f-d.X/d.Z-d.cost c.first

theorem score_at (c : PivotCase) (side : ℤ) (d : Pair) (hz : 0 < d.Z) :
    score c side d (1/d.Z) (d.t/d.Z) = 4*(2+signL c*d.L)-2*rate d c
      +proj c side d.b*(d.s/d.Z)+ang c d.b |d.r| *(1+d.X/d.Z) := by
  unfold score scalar rate s X Y L
  field_simp
  ring

theorem rate_ge (H : d.Crosses c.first) : d.excessAt c.first ≤ rate d c := by
  rw [excessAt,rate,clip,min_eq_right H.angle.le]
  linarith [le_max_right (-1) (d.X/d.Z)]

def lower (c : PivotCase) (side : ℤ) : ℝ :=
  if c = .twoMinusS ∧ 0 < side then 0 else -1
def upper (c : PivotCase) (side : ℤ) : ℝ :=
  if c = .twoMinusS ∧ side < 0 then 0 else 1

structure Row (d : Pair) (c : PivotCase) (side : ℤ) : Prop where
  data : d.Generic c.first
  order : if c.small then d.a ≤ d.b else d.b ≤ d.a
  dir : side = -1 ∨ side = 1
  special : c = .twoMinusS → d.b-d.a ≤ d.h ∧ (side:ℝ)*d.m ≤ 0 ∧ d.w ≤ 0

structure Failed (d : Pair) (c : PivotCase) (side : ℤ) : Prop extends Row d c side where
  lo : lower c side ≤ d.t/d.Z
  hi : d.t/d.Z ≤ upper c side
  bad : score c side d (1/d.Z) (d.t/d.Z) < 0

theorem uncut {c : PivotCase} (h : c ≠ .twoMinusS) (H : d.Crosses c.first)
    (hc : if c.small then d.a ≤ d.b else d.b ≤ d.a)
    (hf : score c 1 d (1/d.Z) (d.t/d.Z) < 0) : Failed d c 1 := by
  have ht := abs_le.mp H.t
  refine ⟨⟨H.toGeneric,hc,.inr rfl,fun he => (h he).elim⟩,?_,?_,hf⟩
  · rw [lower,ite_eq_right (fun hh => h hh.1),le_div_iff₀ H.zp,neg_one_mul];exact ht.1
  rw [upper,ite_eq_right (fun hh => h hh.1),div_le_iff₀ H.zp,one_mul];exact ht.2

