module

public import PeakReview.Proofs.PickSigns

/-! Recover the signed projections, bounds and effective widths of the physical ambiguity. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane.Pick

variable {D q t a c R : ℝ} {Z V W f d : Point} {i j : Fin 2} {E : Rows 2} {b : SwitchPair}

theorem coord_Z (h : b.valid) (f : Point) :
    (chart b).p*(f ⬝ᵥ b.Z) = coord b f (main b)+(chart b).k*coord b f (side b) := by
  have h₀ : coord b b.Z (main b) = ‖b.Z‖ := (outward_mul _).trans (Gain.max_abs _)
  have h₁ : coord b b.Z (side b) = |b.Z (side b)| := outward_mul _
  rw [dot_coords b,h₀,h₁,mul_add,mul_left_comm _ (coord b f (main b)),mul_Z h,mul_one]
  congr 1
  change (chart b).p*(coord b f (side b)*|b.Z (side b)|) =
    (chart b).p*|b.Z (side b)| * coord b f (side b)
  ring

theorem X_eq (h : b.valid) : (chart b).X = |b.V (main b)| :=
  mul_div_cancel_left₀ _ (pos h).ne'
theorem Y_eq (h : b.valid) : (chart b).Y = rev b*coord b b.V (side b) :=
  mul_div_cancel_left₀ _ (pos h).ne'
theorem Y_abs (h : b.valid) : |(chart b).Y| = |b.V (side b)| := by
  rw [Y_eq h,abs_mul,rev_abs,one_mul,coord_abs]

theorem coord_V (h : b.valid) (f : Point) :
    rev b*(f ⬝ᵥ b.V) = (chart b).X*coord b f (main b)+(chart b).Y*coord b f (side b) := by
  rw [X_eq h,Y_eq h,←leading,dot_coords b];ring

theorem abs_diff (h : b.valid) : (chart b).diff = (chart b).p*|b.d ⬝ᵥ b.Z| := by
  have he : (chart b).a-(chart b).u = flip b*((chart b).p*(b.d ⬝ᵥ b.Z)) := by
    rw [coord_Z h,mul_add,mul_left_comm (flip b) (chart b).k,trailing,mul_neg,←sub_eq_add_neg]
    rfl
  rw [Chart.diff,he,abs_mul,flip_abs,one_mul,abs_mul,abs_of_pos (pos h)]

theorem abs_s (h : b.valid) : |(chart b).s| = |b.d ⬝ᵥ b.V| := by
  have he : (chart b).s = flip b*(rev b*(b.d ⬝ᵥ b.V)) := by
    rw [coord_V h,mul_add,mul_left_comm (flip b) (chart b).X,mul_left_comm (flip b) (chart b).Y,
      trailing]
    change (chart b).s = (chart b).X*(chart b).a+(chart b).Y*(-(chart b).b)
    rw [Chart.s,Chart.X,Chart.Y]
    ring
  rw [he,abs_mul,flip_abs,one_mul,abs_mul,rev_abs,one_mul]

theorem k_pos (h : b.valid) (hz : b.Z (side b) ≠ 0) : 0 < (chart b).k :=
  mul_pos (pos h) (abs_pos.mpr hz)

theorem bounds (h : b.valid) : (chart b).Bounds := by
  have hp := pos h
  have hd := h.1.1
  refine ⟨hp,(div_le_one (firstLoss _ h).1).mpr (z_bound h.1).le,
    mul_nonneg hp.le (abs_nonneg _),?_,?_,by rw [abs_a];exact amb h _,abs_nonneg _,amb h _,
    mul_nonneg hp.le (abs_nonneg _),?_,by rw [abs_s h];exact h.2.2⟩
  · exact (mul_le_mul_of_nonneg_left (abs_coord b.Z (side b)) hp.le).trans_eq (mul_Z h)
  · exact one_div_le_one_div_of_le (by norm_num) hd
  rw [abs_diff h];exact mul_le_of_le_one_right hp.le (projection h)

theorem response (h : b.valid) (i : Fin 2) :
    (chart b).data.response i = (chart b).p*|b.V (col b i)| := by
  fin_cases i
  · rfl
  exact abs_y h

theorem totals (h : b.valid) (i : Fin 2) :
    (chart b).p*|b.V i| ≤ (chart b).total := by
  have ht := mul_le_mul_of_nonneg_left (observed h.1 i) (pos h).le
  rw [mul_add,mul_one,sum_Z h] at ht
  rw [Chart.total];linarith only [ht]

