module

public import PeakReview.Proofs.PairSigns

/-! The signed Cayley–Hamilton identity and its two endpoint determinant losses. -/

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

theorem identity (d : Pair) (l : ℝ) : d.g-l*d.s = (d.h+d.f-l)*d.s-d.L := by
  unfold g s X Y L r
  ring

theorem bare (d : Pair) : d.g = (d.h+d.f)*d.s - d.L := by simpa using d.identity 0

namespace Good

theorem a₁ (H : d.Good) : d.a ≤ 1 := by linarith [H.h,abs_nonneg d.h]
theorem b₁ (H : d.Good) : d.b ≤ 1 := by
  have h := H.m;unfold E at h;linarith [abs_nonneg d.m]
theorem r₁ (H : d.Good) : |d.r| ≤ 1 := by linarith [H.w,abs_nonneg d.w]
theorem w₁ (H : d.Good) : |d.w| ≤ 1 := H.w.trans (sub_le_self _ (abs_nonneg _))
theorem m₁ (H : d.Good) : |d.m| ≤ 1 := H.m.trans (sub_le_self _ H.b)
theorem h₁ (H : d.Good) : |d.h| ≤ 1 := H.h.trans (sub_le_self _ H.a)
theorem E₀ (H : d.Good) : 0 ≤ d.E := sub_nonneg.mpr H.b₁
theorem U₀ (H : d.Good) : 0 ≤ d.U := add_nonneg H.a H.b
theorem c₀ (H : d.Good) : 1 ≤ d.c := by unfold c;linarith [H.b₁]

theorem det (H : d.Good) : |d.h*d.f-d.m*d.e| ≤ 2-d.a-d.b := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have h := mul_le_of_le_one_right (abs_nonneg d.h) H.f
  have g := mul_le_of_le_one_right (abs_nonneg d.m) H.e
  linarith [H.h,show |d.m| ≤ 1-d.b from H.m]

theorem col (H : d.Good) : |d.a*d.f-d.b*d.e| ≤ d.U := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg H.a,abs_of_nonneg H.b]
  exact add_le_add (mul_le_of_le_one_right H.a H.f) (mul_le_of_le_one_right H.b H.e)

theorem row (H : d.Good) : |d.b*d.h-d.a*d.m| ≤ d.a+d.b-2*d.a*d.b := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg H.a,abs_of_nonneg H.b]
  have hh := mul_le_mul_of_nonneg_left H.h H.b
  have hm := mul_le_mul_of_nonneg_left H.m H.a
  unfold E at hm
  linarith

theorem parts (H : d.Good) : |d.L| ≤
    (2-d.a-d.b)*|d.r|+d.U*|d.w|+(d.a+d.b-2*d.a*d.b) := by
  unfold L
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right H.det (abs_nonneg _))
      (mul_le_mul_of_nonneg_right H.col (abs_nonneg _))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) H.y).trans H.row

theorem loss (H : d.Good) :
    |d.L| ≤ 2-2*d.a*d.b*|d.r|-2*(1-d.a)*(1-d.b)*(1-|d.r|) := by
  have hh := H.parts
  have hw := mul_le_mul_of_nonneg_left H.w H.U₀
  unfold U at hh hw
  linarith

theorem det₂ (H : d.Good) : |d.L| ≤ 2 := by
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two H.a) H.b) (abs_nonneg d.r)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr H.a₁))
    (sub_nonneg.mpr H.b₁)) (sub_nonneg.mpr H.r₁)
  linarith [H.loss]

end Good

theorem Legal.loss (H : d.Legal first) :
    |d.L| ≤ 2-2*d.a*d.b*|d.r|-2*(1-d.a)*(1-d.b)*(1-|d.r|) := by
  cases first
  · have h := (show d.swap.Good from H).loss
    rw [swap_L,swap_r] at h
    simp only [swap] at h;linarith
  exact (show d.Good from H).loss

theorem Legal.det₂ (H : d.Legal first) : |d.L| ≤ 2 := by
  cases first
  · rw [←swap_L];exact (show d.swap.Good from H).det₂
  exact (show d.Good from H).det₂

