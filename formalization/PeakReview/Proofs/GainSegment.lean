module

public import PeakReview.Proofs.SecondBudget

/-! The implemented scalar action lies on the segment between zero and the clipped dominant ratio. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Scalar

variable {D l q : ℝ} {B : Probe} {j : Fin 2}

namespace Pair

variable {d : Pair} {first : Bool}

theorem clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_pos_segment {a b : ℝ} (ha : 0 ≤ a) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, clip (a*b) = t * clip a := by
  have h₀ : 0 ≤ clip (a*b) := by simpa [clip] using clip_mono (mul_nonneg ha hb.1)
  have h₁ := clip_mono (mul_le_of_le_one_right ha hb.2)
  rcases (h₀.trans h₁).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  exact ⟨_,⟨div_nonneg h₀ h.le,(div_le_one h).mpr h₁⟩,(div_mul_cancel₀ _ h.ne').symm⟩

theorem clip_segment (a : ℝ) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, clip (a*b) = t * clip a := by
  rcases le_total 0 a with h|h
  · exact clip_pos_segment h hb
  simpa only [neg_mul,clip_neg,mul_neg,neg_inj] using clip_pos_segment (neg_nonneg.mpr h) hb

theorem gain_segment (z v : Point) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, gain z v = t * clip (v (dominant z)/z (dominant z)) := by
  unfold gain
  dsimp only
  split
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [one_mul]⟩
  split
  · next h =>
    apply clip_segment
    exact ⟨le_max_right _ _,max_le (sub_le_self _ (div_nonneg
      (sub_nonneg.mpr h.2.2.1.le) (le_min (abs_nonneg _) (abs_nonneg _)))) zero_le_one⟩
  exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul]⟩

theorem gain_le (z v : Point) : |gain z v| ≤ 1 := by
  obtain ⟨t,ht,he⟩ := gain_segment z v
  rw [he,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_le.mpr
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩)

theorem fails_zero (hc : B.aim (clip (B.x (dominant B.z)/B.z (dominant B.z))))
    (h : ¬B.aim (gain B.z B.x)) : ¬B.aim 0 := by
  intro h₀
  apply h
  obtain ⟨t,ht,he⟩ := gain_segment B.z B.x
  let l := clip (B.x (dominant B.z)/B.z (dominant B.z))
  rw [Probe.aim,zero_mul,sub_zero] at h₀
  rw [Probe.aim,he,show B.g-t*l*B.s = (1-t)*B.g+t*(B.g-l*B.s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hc ht.1]

theorem ordered_M (B : Probe) (i) : (ordered B i).M = ‖B.z‖ := by
  change max |B.z i| |B.z (other i)| = _
  rcases le_total |B.z (other i)| |B.z i| with h|h
  · rw [max_eq_left h,Plane.max_coord B.z i h]
  rw [max_eq_right h,Plane.max_coord B.z (other i) (by rwa [Plane.twice])]

theorem ordered_balance (B : Probe) (i) :
    abs (|(ordered B i).Z| - |(ordered B i).t|) = balance B.z := by
  fin_cases i
  · rfl
  exact abs_sub_comm _ _

theorem ordered_test (B : Probe) (i) :
    (ordered B i).X/(ordered B i).Z*((ordered B i).Y/(ordered B i).t) =
    (B.x 0/B.z 0)*(B.x 1/B.z 1) := by
  rw [ordered_X,ordered_Y]
  fin_cases i
  · rfl
  exact mul_comm _ _

