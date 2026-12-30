module

public import PeakReview.Proofs.SampleWidths

/-! The full list of width inequalities, including both endpoint products in the parameter. -/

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

set_option maxHeartbeats 1400000 in
theorem width_rows : Satisfies (point i c u) Directions.widths := by
  have hz := h.viewZ.pos
  have hv := h.viewV.pos
  have hx := h.viewX.pos
  have hm : (u.S.w.m:ℝ) ≤ M₀ := by exact_mod_cast (show u.S.w.m ≤ N₀ from min_le_left ..)
  have hn : (u.S.w.n₂:ℝ) ≤ M₀ := by exact_mod_cast (show u.S.w.n₂ ≤ N₀ from min_le_left ..)
  simp only [Directions.widths,okCons,okNil,and_true,slack,pad,q_smul,Quad.val,l_sub,l_smul,
    Nat.cast_ofNat,Nat.cast_one,mul_one,Directions.W,Directions.Z,Directions.Q,Directions.V,
    Directions.X,g,m,n₂,Directions.H,r,s,F,U,L,G,J,Directions.t,o,q,v₁,w₁,Lin.val,Nat.reduceMod,point]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.x_products⟩
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right h.Vlen.1 hz.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (h.minX.trans h.mXle) hv.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (by exact_mod_cast h.g_upper : (u.S.w.g:ℝ) ≤ M₀) hz.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hm hz.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hn hz.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr h.hr) hv.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr h.gm) hz.le)
  · rw [← mul_div_assoc,sub_nonneg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.failed.1 : (u.s:ℝ) ≤ 2*u.F₃) hx.le
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr h.F_U) hx.le)
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Int.cast_le.mpr (G_L u)) hx.le)
  · unfold ratioZ;field_simp;linarith only [h.room_m,h.Zlen.1]
  · unfold ratioZ;field_simp;linarith only [h.room_n,h.Zlen.1]
  · unfold ratioV;field_simp;linarith only [h.room_h,h.Vlen.1]
  · unfold ratioV;field_simp;linarith only [h.room_j,h.Vlen.1]
  linarith only [h.s_limit]

