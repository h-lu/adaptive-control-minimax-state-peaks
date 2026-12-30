module

public import PeakReview.Proofs.DomainCaps

/-! The eight common and domain-dependent scale inequalities at a surviving cell. -/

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

set_option maxHeartbeats 1600000 in
theorem region_rows : Satisfies (point i c u) (region (scenario i c)) := by
  have hz := h.viewZ.pos
  have hv := h.viewV.pos
  have hx := h.viewX.pos
  have h₀ : 0 ≤ (u.S.q.lo:ℝ) := by linarith only [h.qlo]
  have h₁ := mul_le_mul_of_nonneg_left h.minV h₀
  rw [region]
  rw [okMore]
  constructor
  · simp only [okCons,okNil,and_true,q_sub,Quad.val,l_sub,l_smul,Nat.cast_ofNat,
      h.majorX,h.bigX,h.majorV,Directions.V,X,q,Lin.val,Nat.reduceMod,point,ratioV,ratioX,param]
    repeat' apply And.intro
    all_goals field_simp
    all_goals linarith only [h.minX,h.minV,h.qle,h₁]
  rcases h.mid with hd|hd
  · have he : (scenario i c).later = false := by simp [scenario,which,hd]
    have hu := (h.firstRegion hd).1
    have hw := (h.firstRegion hd).2.1
    have hu' := mul_le_mul_of_nonneg_left hw h₀
    have hp := mul_le_mul_of_nonneg_right h.qlo ((by norm_num : (0:ℝ) ≤ M₀).trans h.minZ)
    obtain ⟨ha,hb,hc⟩ := h.first_sum hd
    simp only [he,Bool.cond_false,okCons,okNil,and_true,pad,q_sub,q_smul,Quad.val,
      l_sub,l_smul,Nat.cast_ofNat,Nat.cast_one,h.majorZ,h.majorV,h.bigV,Directions.Z,
      Directions.W,Directions.V,o,q,Lin.val,Nat.reduceMod,point,ratioV,ratioZ,param]
    repeat' apply And.intro
    all_goals field_simp
    all_goals linarith only [h.minZ,h.Zlen.1,hu,hw,hu',hp,ha,hb,hc,hv]
  have he : (scenario i c).later = true := by simp [scenario,which,hd]
  obtain ⟨hu,hw⟩ := h.nextRegion hd
  have hu' := mul_le_mul_of_nonneg_left h.Vlen.1 h₀
  have hp := mul_le_mul_of_nonneg_right h.qle ((by norm_num : (0:ℝ) ≤ M₀).trans h.minZ)
  simp only [he,Bool.cond_true,okCons,okNil,and_true,pad,q_sub,q_smul,Quad.val,
    l_sub,l_smul,Nat.cast_ofNat,Nat.cast_one,h.majorZ,h.bigV,Directions.Z,
    Directions.V,o,q,Lin.val,Nat.reduceMod,point,ratioV,ratioZ,param]
  repeat' apply And.intro
  all_goals field_simp
  all_goals linarith only [hu,hw,hu',hp,h.Zlen.1,h.minV]

