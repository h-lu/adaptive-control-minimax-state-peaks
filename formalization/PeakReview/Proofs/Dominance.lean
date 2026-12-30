module

public import PeakReview.Proofs.PlaneTools

/-! Dominant coordinate and the two homogeneous factors in the clipped gain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z p d : Point} {i j : Fin 2} {K : Policy 2}

namespace Gain

variable {v f : Point} {δ c M h w : ℝ}

theorem max_abs (z : Point) : |z (dominant z)| = ‖z‖ := by
  unfold dominant
  split
  next h => exact (max_coord z 0 h).symm
  next h => exact (max_coord z 1 (le_of_not_ge h)).symm

theorem mag_other (z : Point) : |z (other (dominant z))| = ‖z‖-balance z := by
  rw [←max_abs,dominant,balance]
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    change |z 1| = _
    ring
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    change |z 0| = _
    ring

theorem sum_abs (v : Point) (i : Fin 2) : oneNorm v = |v i|+|v (other i)| := by
  fin_cases i
  · rfl
  exact add_comm _ _

theorem sum_le (v : Point) : oneNorm v ≤ 2*‖v‖ := by
  unfold oneNorm
  linarith [abs_coord v 0,abs_coord v 1]

theorem width (z : Point) : oneNorm z = 2*‖z‖-balance z := by
  rw [sum_abs z (dominant z),max_abs,mag_other];ring

theorem box_dot (hf : f ∈ box 2 1) (v : Point) : |f ⬝ᵥ v| ≤ oneNorm v := by
  rw [dot 0,sum_abs v 0]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hf _))
    (mul_le_of_le_one_left (abs_nonneg _) (hf _))

theorem clip_factor (s : ℝ) : ∃ c ∈ Set.Icc (0 : ℝ) 1, clip s = c*s := by
  rcases lt_or_ge s (-1) with h|h
  · have hs : s < 0 := by linarith
    refine ⟨-1/s,⟨div_nonneg_of_nonpos (by norm_num) hs.le,(div_le_iff_of_neg hs).mpr (by linarith)⟩,?_⟩
    rw [div_mul_cancel₀ _ hs.ne,clip,min_eq_right (by linarith),max_eq_left h.le]
  rcases le_or_gt s 1 with h'|h'
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [clip,min_eq_right h',max_eq_right h,one_mul]⟩
  refine ⟨1/s,⟨by positivity,(div_le_iff₀ (by linarith : 0 < s)).mpr (by linarith)⟩,?_⟩
  rw [div_mul_cancel₀ _ (by linarith),clip,min_eq_left h'.le,max_eq_right (by norm_num)]

theorem damp (hδ : δ < 1) (hm : 0 < M)
    (ht : max (1-(1-δ)/M) 0 ≠ 0) :
    let θ := max (1-(1-δ)/M) 0
    θ ∈ Set.Icc (0 : ℝ) 1 ∧ (1-θ)*M = 1-δ := by
  have hp : 0 < 1-(1-δ)/M := lt_of_not_ge fun h => ht (max_eq_right h)
  rw [max_eq_left hp.le]
  exact ⟨⟨hp.le,sub_le_self _ (div_nonneg (by linarith) hm.le)⟩,
    by rw [sub_sub_cancel,div_mul_cancel₀ _ hm.ne']⟩

