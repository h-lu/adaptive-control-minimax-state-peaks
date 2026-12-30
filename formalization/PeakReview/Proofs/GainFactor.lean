module

public import PeakReview.Proofs.Dominance

/-! Every nonzero gain leaves the necessary margin in both coordinates. -/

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

theorem factor (hg : gain z v ≠ 0) :
    1 < ‖z‖ ∧ ∃ c ∈ Set.Icc (0 : ℝ) 1,
      gain z v = c*(v (dominant z)/z (dominant z)) ∧
      ∀ i, 1-balance z ≤ (1-c)*|v i| := by
  unfold gain at hg ⊢
  dsimp only at hg ⊢
  split
  next h =>
    obtain ⟨c,hc,he⟩ := clip_factor (v (dominant z)/z (dominant z))
    exact ⟨h.1,c,hc,he,fun i => (sub_nonpos.mpr h.2).trans
      (mul_nonneg (sub_nonneg.mpr hc.2) (abs_nonneg _))⟩
  next hn =>
    rw [ite_eq_right hn] at hg
    split
    next h =>
      rw [ite_eq_left h] at hg
      let m := min |v 0| |v 1|
      let θ := max (1-(1-balance z)/m) 0
      have hm : 0 < m := by
        obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp h.2.2.2.ne'
        exact lt_min (abs_pos.mpr (fun he => h₀ (by rw [he,zero_div])))
          (abs_pos.mpr (fun he => h₁ (by rw [he,zero_div])))
      have ht : θ ≠ 0 := by
        intro he
        change clip (v (dominant z)/z (dominant z)*θ) ≠ 0 at hg
        exact hg (by rw [he,mul_zero];norm_num [clip])
      obtain ⟨hθ,he⟩ := damp h.2.2.1 hm ht
      obtain ⟨c,hc,hc'⟩ := clip_factor (v (dominant z)/z (dominant z)*θ)
      have hs : c*θ ≤ θ := mul_le_of_le_one_left hθ.1 hc.2
      refine ⟨h.1,c*θ,⟨mul_nonneg hc.1 hθ.1,hs.trans hθ.2⟩,hc'.trans ?_,?_⟩
      · ring
      intro i
      have hi : m ≤ |v i| := by
        fin_cases i
        · exact min_le_left _ _
        exact min_le_right _ _
      exact he.symm.le.trans (mul_le_mul (sub_le_sub_left hs _) hi hm.le
        (sub_nonneg.mpr (hs.trans hθ.2)))
    next h => exact (hg (ite_eq_right h)).elim

theorem denom (hg : gain z v ≠ 0) :
    v (dominant z) ≠ 0 ∧ z (dominant z) ≠ 0 := by
  obtain ⟨_,c,_,he,_⟩ := factor hg
  exact ⟨fun h => hg (by rw [he,h,zero_div,mul_zero]),fun h => hg (by rw [he,h,div_zero,mul_zero])⟩

theorem cancel (z v : Point) (i) :
    translation z v i ⬝ᵥ v = gain z v * v i := by
  by_cases hg : gain z v = 0
  · simp [translation,hg]
  rw [dot (dominant z)]
  simp only [translation,ite_eq_right hg,ite_eq_left rfl,other_ne,ite_false,zero_mul,add_zero]
  exact div_mul_cancel₀ _ (denom hg).1

theorem scalar (hc : 0 ≤ c) (hh : |h| ≤ M) (hw : |h-w| ≤ 1+(M-δ))
    (he : 1-δ ≤ (1-c)*|w|) : |h-c*w| ≤ M := by
  rw [abs_le] at hh hw ⊢
  rcases le_total 0 w with hp|hp
  · rw [abs_of_nonneg hp] at he
    constructor <;> linarith [mul_nonneg hc hp]
  rw [abs_of_nonpos hp] at he
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hc hp]

