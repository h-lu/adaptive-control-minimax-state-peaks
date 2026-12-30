module

public import PeakReview.Proofs.BoxCaps

/-! The first coordinate of V obeys the full-charge and the half-charge bounds in domain one and the latter bound in domain two. -/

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

namespace Small
variable (h : Small i c t u)
include h

theorem v_cost_full (hd : i.val/8 ≠ 2) :
    ((c 2).hi:ℝ) + u.S.w.g ≤ M₀ + zlen c *
      ((1-costA u)*zdir c+(1-costB u)*(1-zdir c)) + zlen c/20000 + 51 := by
  have hx := h.vmax
  rw [limitV,h.mode,ite_eq_right hd] at hx
  have hy := h.loss_vx.trans (add_le_add_left ((of_decide_eq_true
    (Bool.and_eq_true_iff.mp h.ov).1).trans hx) 50)
  have hv := Int.cast_le (R := ℝ) |>.mpr hy
  rw [Int.cast_add,Int.cast_sub,Int.cast_add] at hv
  have ht := box_estimate h.viewZ h.actA.full_cost h.actB.full_cost
  have he : (N₀:ℝ) = M₀ := by norm_num [tScale]
  rw [he,Int.cast_ofNat] at hv
  linarith only [ht,hv]

theorem v_cost_half :
    2*((c 2).hi:ℝ) + 3*u.S.w.g ≤ 2*M₀ + zlen c *
      ((2-costA u)*zdir c+(2-costB u)*(1-zdir c)) + zlen c/10000 + 104 := by
  by_cases hd : i.val/8 = 2
  · have hx := h.vmax
    rw [limitV,h.mode,ite_eq_left hd] at hx
    have hy := h.loss_vx.trans (add_le_add_left ((of_decide_eq_true
      (Bool.and_eq_true_iff.mp h.ov).1).trans hx) 50)
    have hv := Int.cast_le (R := ℝ) |>.mpr hy
    rw [Int.cast_add,Int.cast_sub,Int.cast_add] at hv
    have ht := box_estimate h.viewZ h.actA.half_cost h.actB.half_cost
    have he : (N₀:ℝ) = M₀ := by norm_num [tScale]
    rw [he,Int.cast_ofNat,Base.A,Base.B] at hv
    have hf := downTwo (3*u.S.w.g)
    rw [Int.cast_mul,Int.cast_ofNat] at hf
    linarith only [ht,hv,hf]
  have ht := proj_max (j := N₀) h.actA h.actB h.viewZ h.zproj
  linarith only [ht,h.v_cost_full hd]

theorem v_cost_half_scaled :
    2*((c 2).hi / zlen c) + 3*(u.S.w.g/zlen c) ≤ 2*ratioZ c +
      ((2-costA u)*zdir c+(2-costB u)*(1-zdir c)) + 2/1024 := by
  have hz := h.viewZ.pos
  unfold ratioZ; field_simp
  linarith only [h.v_cost_half,h.Zlen.1]

theorem input_rows : Satisfies (point i c u) (inputRows (scenario i c)) := by
  have ha := mul_le_mul_of_nonneg_right h.actA.a1 (sub_nonneg.mpr h.viewZ.p1)
  have hb := mul_le_mul_of_nonneg_right h.actB.a1 h.viewZ.p0
  have ha' := mul_nonneg h.actA.a0 h.viewZ.p0
  have hb' := mul_nonneg h.actB.a0 (sub_nonneg.mpr h.viewZ.p1)
  rw [inputRows,okMore]
  constructor
  · simp only [okCons,okNil,and_true,pad,q_smul,Quad.val,l_sub,l_smul,
      Directions.Z,o,g,a,b,z,Directions.h,v₁,Lin.val,Nat.reduceMod,point,Nat.cast_ofNat]
    repeat' apply And.intro
    all_goals linarith only [h.v_cost_half_scaled,ha,hb,ha',hb']
  by_cases hd : i.val/8 = 2
  · have he : (scenario i c).later = true := decide_eq_true hd
    rw [he,Bool.cond_true];exact okNil
  have he : (scenario i c).later = false := decide_eq_false hd
  have hz := h.viewZ.pos
  have hc : (c 2).hi / zlen c + u.S.w.g/zlen c ≤ ratioZ c +
      ((1-costA u)*zdir c+(1-costB u)*(1-zdir c)) + 1/1024 := by
    unfold ratioZ; field_simp
    linarith only [h.v_cost_full hd,h.Zlen.1]
  simp only [he,Bool.cond_false,okCons,okNil,and_true,slack,pad,q_smul,Quad.val,l_sub,l_smul,
    Directions.Z,o,g,a,b,z,Directions.h,v₁,Lin.val,Nat.reduceMod,point,Nat.cast_ofNat,Nat.cast_one]
  constructor <;> linarith only [hc,ha,hb]

