module

public import PeakReview.Proofs.SupportCost

/-! Passing from normalized cost bounds to the individual linear and quadratic inequalities in the certificate book. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh.Normal

open Check Depth E7
local notation "N₀" => tScale
local notation "M₀" => (1048576 : ℝ)

variable {i : Fin 32} {c t : Cell 9} {u : E7.Last}
  {P Q T P' Q' : Ray} {I K A B Z Z' : ZI}


open Mesh.Dual Mesh.Dual.Directions
variable {e : Dual.Point} {d : Case} {P₀ P₁ : Lin} {s₀ s₁ : Bool}

variable {C P₃ P₄ D Y₀ : Lin}

theorem slab_rows (ho : o.val e = 1)
    (hs : SlabCost (C.val e) (P₃.val e) (P₄.val e) (D.val e) (Y₀.val e) 1 1) :
    Satisfies e (Directions.slab C P₃ P₄ D Y₀) := by
  simp only [Directions.slab,okCons,okNil,and_true,slack,pad,q_smul,q_sub,Quad.val,l_add,l_sub,l_smul,
    Nat.cast_one,Nat.cast_ofNat,ho]
  repeat' apply And.intro
  all_goals linarith only [hs.left,hs.right,hs.top]

set_option maxHeartbeats 500000 in
theorem star_rows (ho : o.val e = 1) (ha : a.val e ≤ 1) (hb : b.val e ≤ 1)
    (ha₀ : 0 ≤ a.val e) (hb₀ : 0 ≤ b.val e) (hd : 0 ≤ D.val e)
    (hp : 0 ≤ P₃.val e) (hp' : P₃.val e ≤ 1)
    (hs : SlabCost (C.val e/2) (P₃.val e) (P₄.val e) (D.val e) (Y₀.val e/2)
      (1-a.val e/2) (1-b.val e/2)) :
    Satisfies e (Directions.star C P₃ P₄ D Y₀) := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp')
  have h₂ := mul_le_mul_of_nonneg_right hb hp
  simp only [Directions.star,okCons,okNil,and_true,pad,q_smul,q_sub,Quad.val,l_add,l_sub,l_smul,
    Nat.cast_ofNat,ho]
  repeat' apply And.intro
  all_goals linarith only [hs.left,hs.right,hs.top,hs.box,h₁,h₂,mul_nonneg ha₀ hd,mul_nonneg hb₀ hd]

def firstR (c : Cell 9) (u : E7.Last) : ℝ :=
  (c 4).hi/vlen c - ratioV c u + 2*(u.h/vlen c)
def firstS (c : Cell 9) (u : E7.Last) : ℝ :=
  (c 5).hi/vlen c - ratioV c u + 2*(u.j/vlen c)
def firstPair (c : Cell 9) (u : E7.Last) : ℝ :=
  2*((c 4).hi/vlen c - ratioV c u) + 3*(u.S.r/vlen c)

theorem Rval : R.val (point i c u) = firstR c u := by
  change _ - _ + ((2:ℕ):ℝ)*_ = _
  rw [Nat.cast_ofNat];rfl
theorem Sval : S.val (point i c u) = firstS c u := by
  change _ - _ + ((2:ℕ):ℝ)*_ = _
  rw [Nat.cast_ofNat];rfl
theorem Pval : P₂.val (point i c u) = firstPair c u := by
  change ((2:ℕ):ℝ)*_ + ((3:ℕ):ℝ)*_ = _
  rw [Nat.cast_ofNat,Nat.cast_ofNat];rfl

namespace Small
variable (h : Small i c t u)
include h

theorem approxR : firstR c u ≤ u.S.one.first/vlen c + 1/8192 := by
  have he : 2*u.h + (c 4).hi - u.S.q.lo ≤ u.S.one.first + 71 := by
    have hs : u.h ≤ roundUp (u.S.one.first+u.S.q.hi-u.x.x.lo) 2 := h.hdef.trans_le (min_le_right ..)
    have := ceil_half (u.S.one.first+u.S.q.hi-u.x.x.lo)
    have := h.loss_xx
    have := h.qgap; omega
  have hr : 2*(u.h:ℝ) + (c 4).hi - u.S.q.lo ≤ u.S.one.first + 71 := by exact_mod_cast he
  have hv := h.viewV.pos
  unfold firstR ratioV;field_simp
  linarith only [hr,h.Vlen.1]

theorem approxS : firstS c u ≤ u.S.one.second/vlen c + 1/8192 := by
  have he : 2*u.j + (c 5).hi - u.S.q.lo ≤ u.S.one.second + 71 := by
    have hs : u.j ≤ roundUp (u.S.one.second+u.S.q.hi-u.x.y.lo) 2 := h.jdef.trans_le (min_le_right ..)
    have := ceil_half (u.S.one.second+u.S.q.hi-u.x.y.lo)
    have := h.loss_xy
    have := h.qgap; omega
  have hr : 2*(u.j:ℝ) + (c 5).hi - u.S.q.lo ≤ u.S.one.second + 71 := by exact_mod_cast he
  have hv := h.viewV.pos
  unfold firstS ratioV;field_simp
  linarith only [hr,h.Vlen.1]

theorem approxPair : firstPair c u/2 ≤ u.S.one.star/vlen c + 1/8192 := by
  have he : 2*((c 4).hi - u.S.q.lo)+3*u.S.r ≤ 2*u.S.one.star + 141 := by
    have := h.star; have := h.loss_xx;have := of_decide_eq_true (Bool.and_eq_true_iff.mp h.ox).1
    have := h.qgap;omega
  have hr : 2*(((c 4).hi:ℝ) - u.S.q.lo)+3*u.S.r ≤ 2*u.S.one.star + 141 := by exact_mod_cast he
  have hv := h.viewV.pos
  unfold firstPair ratioV;field_simp
  linarith only [hr,h.Vlen.1]

