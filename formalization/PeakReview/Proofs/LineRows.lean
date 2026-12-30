module

public import PeakReview.Proofs.TwinCuts

/-! The directed support inequalities on all terminal domains under consideration. -/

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

theorem direction_rows {C B L D : Lin} (ho : o.val e = 1)
    (hs : Twin (x.val e) (v.val e) (D.val e) (C.val e - B.val e) (L.val e)) :
    Satisfies e (directions C B L D) := by
  simp only [directions,okCons,okNil,and_true,pad,q_smul,q_sub,Quad.val,l_add,l_sub,l_smul,
    Nat.cast_ofNat,ho,w,y]
  repeat' apply And.intro
  all_goals linarith only [hs.left,hs.right]

namespace Small
variable (h : Small i c t u)
include h

theorem lineRowsF : Satisfies (point i c u)
    (directions F U (x₁-Directions.V+r) (scenario i c).Y) := by
  apply direction_rows rfl
  rw [eval_Y]
  have hc : u.F₃/xlen c - u.two.rawF/xlen c ≤ 2 := by
    have hh := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr h.F_U) h.viewX.pos.le
    linarith
  refine twin_cuts h.viewX h.viewV h.startY h.measuredY.2.2.hi hc h.fDir_limit ?_
    h.fDir_shift h.baseF_good h.line_F
  unfold baseF
  rw [Int.cast_sub,sub_div]
  exact le_add_of_nonneg_right (by norm_num)

theorem lineRowsG : Satisfies (point i c u)
    (directions G L (y₁-Directions.V) (scenario i c).Y) := by
  apply direction_rows rfl
  rw [eval_Y]
  have hc : u.G₃/xlen c - u.two.second/xlen c ≤ 2 := by
    have hh := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr (G_L u)) h.viewX.pos.le
    linarith
  refine twin_cuts h.viewX h.viewV h.startY h.measuredY.2.2.hi hc h.gDir_limit ?_
    h.gDir_shift h.baseG_good h.line_G
  unfold baseG
  rw [Int.cast_sub,sub_div]
  exact le_add_of_nonneg_right (by norm_num)

