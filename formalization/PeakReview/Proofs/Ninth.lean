module

public import PeakReview.Proofs.Controllers

/-! The all-zero branch of the nine-step law can spend the full remaining budget at the last transition. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Nine

variable {D : ℝ} {A : Plant 2} {w : Noise 2} {t : ℕ} {K : Policy 2}

def zeros (t : ℕ) := segment (fun _ => (0 : Point)) t

@[simp] theorem zeros_len (t : ℕ) : (zeros t).length = t+1 := by simp [zeros,segment]
@[simp] theorem zeros_last (t : ℕ) : lastState (zeros t) = 0 := segment_last ..

theorem zeros_succ (t : ℕ) : zeros (t+1) = zeros t ++ [0] := segment_succ ..

theorem complete_zero (D : ℝ) (t : ℕ) : completePolicy true D (zeros t) = 0 := by
  have hh : completeBook true D (zeros t) = startBook D 0 := by
    cases t with
    | zero => rfl
    | succ t =>
      rw [zeros_succ,completeBook,List.drop_append_of_le_length (by simp)]
      simp [completeStep]
  rw [completePolicy,hh];rfl

def law (D : ℝ) : Policy 2 := fun h =>
  if h = zeros 8 then (P D-1) • axis 0 else completePolicy true D h

theorem at_zero (D : ℝ) : law D [0] = 0 := by
  rw [law,ite_eq_right (fun h => by simpa using congrArg List.length h)]
  rfl

theorem before (D : ℝ) (h : List Point) (hh : h.length < 9) :
    law D h = completePolicy true D h := by
  rw [law,ite_eq_right]
  intro he;rw [he,zeros_len] at hh;omega

theorem first_path (D : ℝ) (A : Plant 2) (w : Noise 2) (ht : t ≤ 8) :
    path (law D) A w 0 t = path (completePolicy true D) A w 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path,path,before D _ (by rw [path_length];omega),ih (by omega)]

theorem zero_from (h : path (law D) A w 0 8 = zeros 8) :
    state (law D) A w 0 9 = (P D-1) • axis 0+w 8 := by
  have he : state (law D) A w 0 8 = 0 := (congrArg lastState h).trans (zeros_last _)
  rw [state_succ,he,mulVec_zero,h,zero_add,law,ite_eq_left rfl]

theorem axis_le : ‖(axis 0 : Point)‖ ≤ 1 := by
  apply (norm_iff zero_le_one).mpr
  intro i;unfold axis;split <;> simp

theorem through_le (hc : peak D (completePolicy true D) = ENNReal.ofReal (P D))
    (hD : 2 ≤ D) : through D (law D) 9 ≤ ENNReal.ofReal (P D) := by
  apply cost_le
  intro A ha w hw t ht
  rw [←hc]
  have hh (he : path (law D) A w 0 t = path (completePolicy true D) A w 0 t) :
      ENNReal.ofReal ‖state (law D) A w 0 t‖ ≤ peak D (completePolicy true D) := by
    rw [show state (law D) A w 0 t = state (completePolicy true D) A w 0 t from congrArg lastState he]
    exact state_le_allCost ha hw t
  rcases show t ≤ 8 ∨ t = 9 by omega with h|rfl
  · exact hh (first_path _ _ _ h)
  by_cases he : path (law D) A w 0 8 = zeros 8
  · rw [hc,zero_from he]
    apply ENNReal.ofReal_le_ofReal
    apply (norm_add_le ..).trans
    have hp : 0 ≤ P D-1 := by unfold P;nlinarith
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
    linarith only [mul_le_of_le_one_right hp axis_le,hw 8]
  apply hh
  have he' : law D (path (law D) A w 0 8) = completePolicy true D (path (law D) A w 0 8) :=
    ite_eq_right he
  rw [path,he',first_path D A w (le_refl 8)]
  symm;rw [path]

