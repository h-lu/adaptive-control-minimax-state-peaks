module

public import PeakReview.Proofs.GainFactor
public import PeakReview.Proofs.PlaneAttack

/-! The entire normalized slice translates into the unit box. -/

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

theorem translated_row (hf : f ∈ single z v i) :
    f-translation z v i ∈ box 2 1 := by
  by_cases hg : gain z v = 0
  · simpa [translation,hg] using (show f ∈ box 2 1 from hf.1)
  obtain ⟨hM,c,hc,he,hm⟩ := factor hg
  let j := dominant z
  intro k
  rw [Pi.sub_apply]
  rcases cases j k with rfl|rfl
  · have h₁ : |f j*z j| ≤ ‖z‖ := by
      rw [abs_mul,max_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf.1 j)
    have h₂ : |f j*z j-v i| ≤ 1+(‖z‖-balance z) := by
      have ht : |f ⬝ᵥ z-v i| ≤ 1 := hf.2
      rw [show f j*z j-v i = (f ⬝ᵥ z-v i) - f (other j)*z (other j) by rw [dot j];ring]
      apply (abs_sub _ _).trans
      rw [abs_mul,←mag_other]
      exact add_le_add ht (mul_le_of_le_one_left (abs_nonneg _) (hf.1 _))
    have hf' := scalar hc.1 h₁ h₂ (hm i)
    have hc' : translation z v i j * z j = c*v i := by
      simp only [translation,ite_eq_right hg,j,ite_eq_left rfl]
      rw [he]
      have hh := denom hg
      field_simp [hh.1,hh.2]
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (denom hg).2)
    rw [←abs_mul,sub_mul,hc',one_mul,max_abs]
    exact hf'
  simp only [translation,ite_eq_right hg,j,other_ne,ite_false,sub_zero]
  exact hf.1 _

theorem shifted (hD : 0 ≤ D) (h : oneNorm v ≤ 2+2*D) {H : Plant 2} (hf : fits (single z v) H)
    (hw : ‖u‖ ≤ 1) : ‖D • (H *ᵥ v - gain z v • v) + u‖ ≤ P D := by
  rw [norm_iff (P_pos hD).le]
  intro i
  have hb := box_dot (translated_row (hf i)) v
  rw [sub_dotProduct,cancel] at hb
  change |D * (H i ⬝ᵥ v - gain z v * v i) + u i| ≤ P D
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hD,P]
  linarith only [mul_le_mul_of_nonneg_left (hb.trans h) hD,(norm_iff zero_le_one).mp hw i]

theorem translated : Claim.translated := by
  intro D z v hD _ _ hn
  exact ⟨cancel z v,fun _ _ hf => translated_row hf,
    fun _ _ hf hw => shifted (by linarith) (le_of_not_gt fun h => hn (.inl h)) hf hw⟩

