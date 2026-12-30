module

public import PeakReview.Proofs.MeanCost

/-! From any surviving contraction on a narrow cell to the conjunction of all inequalities checked by the finite proof. -/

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

theorem second_rows {C I D : Lin} (ho : o.val e = 1)
    (hs : Twin (I.val e) (z.val e) (D.val e) (2*C.val e-1) (w₁.val e - Directions.Z.val e)) :
    Satisfies e (singleSecond C I D) := by
  simp only [singleSecond,okCons,okNil,and_true,pad,q_smul,q_sub,Quad.val,l_add,l_sub,l_smul,
    Nat.cast_ofNat,ho,Directions.h]
  repeat' apply And.intro
  all_goals linarith only [hs.left,hs.right]

namespace Small
variable (h : Small i c t u)
include h

theorem last_rows :
    let d := scenario i c
    Satisfies (point i c u)
      (bif d.later then [] else singleSecond L x d.E ++ singleSecond S v d.D) := by
  by_cases hd : i.val/8 = 2
  · have he : (scenario i c).later = true := decide_eq_true hd
    simp only [he,Bool.cond_true,okNil]
  have he : (scenario i c).later = false := decide_eq_false hd
  simp only [he,Bool.cond_false,okMore]
  constructor
  · apply second_rows rfl
    rw [eval_E]
    exact h.meanL hd
  apply second_rows rfl
  rw [Sval,eval_D]
  exact h.meanS hd

theorem support_rows : Satisfies (point i c u) (Directions.supports (scenario i c)) := by
  unfold Directions.supports
  rw [okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.slabR,h.slabS⟩,h.slabPair⟩,h.slabU⟩,h.slabFZ⟩,h.slabL⟩,
    h.slabFV⟩,h.slabG⟩,h.lineRowsG⟩,h.lineRowsF⟩,h.both_rows⟩,h.last_rows⟩

theorem all_rows : Satisfies (point i c u) (Directions.rows (scenario i c)) := by
  unfold Directions.rows
  rw [okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore,okMore]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.objective_row,h.ratio_rows⟩,h.width_rows⟩,h.region_rows⟩,h.rowsZ⟩,
    h.rowsV⟩,h.rowsX⟩,h.input_rows⟩,h.rowsD⟩,h.rowsE⟩,h.rowsY⟩,h.support_rows⟩

end Small

def rejectsAll (i : Fin 32) :=
  ∀ j : Fin 64, allowed (config i.val j.val) → rejects (config i.val j.val)

theorem clear_of_rows (hm : middle i) (h : rejectsAll i) : Depth.clear i 250 := by
  intro c hc hw
  cases he : termContract i c with
  | none => rfl
  | some t =>
    obtain ⟨u,hu⟩ := live he
    have hs : Small i c t u := ⟨⟨hu,hm,hc⟩,hw⟩
    obtain ⟨j,hj⟩ := specified i.val (zdir c) (vdir c) (xdir c)
    have hh := h j
    rw [hj] at hh
    exact (hh (allowed_which ..) _ (proper_of_extent hs.start_bounds) hs.start_bounds hs.all_rows).elim

