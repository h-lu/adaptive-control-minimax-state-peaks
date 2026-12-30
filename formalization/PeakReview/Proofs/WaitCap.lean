module

public import PeakReview.Proofs.WaitOneNorm

/-! The max-norm test after clearing the ratio of projection budgets. -/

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

namespace Excess

theorem directed (H : d.Excess q) {v : ℝ} (hv : 0 < v) (he : d.X = -v) (hy : 0 < d.Y) :
    d.g ≤ d.b*(v+d.Y)+d.a*d.E*(d.Y-v)-d.a*d.τ*v := by
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp H.m).2 hy.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp H.e).1 hv.le
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp H.f).2 hy.le
  have h₄ : d.E+d.τ ≤ d.h := by unfold E τ c;linarith [(abs_le.mp H.f).2]
  rw [g,he]
  linarith [mul_le_mul_of_nonneg_left h₁ H.a,mul_le_mul_of_nonneg_left h₂ H.b,
    mul_le_mul_of_nonneg_left h₃ H.b,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ hv.le) H.a]

theorem cap (H : d.Excess q) (hx : |d.X| ≤ 1+q/2) (hy : |d.Y| ≤ 1+q/2) : False := by
  let v := -d.X
  have hv : 0 < v := neg_pos.mpr (H.Xneg hx)
  have hv' : v ≤ 1+q/2 := (neg_le_abs _).trans hx
  have he : d.X = -v := (neg_neg _).symm
  have hs : d.s = -d.a*v + d.b*d.Y := by rw [s,he,mul_neg,neg_mul]
  have hw : 0 < d.Y := pos_of_mul_pos_right (show 0 < d.b*d.Y by
    linarith [H.sp,mul_nonneg H.a hv.le]) H.b
  have hl : d.b*(v+d.Y)+d.a*d.E*(d.Y-v) ≤ v+d.Y := by
    have hi : 0 ≤ v+d.Y-d.a*(d.Y-v) := by
      linarith [mul_le_of_le_one_left hw.le H.toGood.a₁,mul_nonneg H.a hv.le]
    have h := mul_nonneg H.toGood.E₀ hi
    unfold E at h ⊢;linarith
  have h₁ := mul_le_mul_of_nonneg_right ((H.directed hv he hw).trans (sub_le_sub_right hl _)) H.slo
  have h₂ := mul_le_mul_of_nonneg_left H.strong.le (mul_nonneg H.a hv.le)
  let m := d.a*(q-d.s)
  have hm : 0 ≤ m := mul_nonneg H.a (sub_nonneg.mpr H.shi)
  have hm' : m ≤ d.s := (mul_le_of_le_one_left (sub_nonneg.mpr H.shi)
    H.toGood.a₁).trans (by linarith [H.half])
  have h₃ := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr hm')
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (add_nonneg H.slo hm)
  have h₅ : d.s-(2-d.U)*v ≤ d.Y-v := by
    unfold U
    linarith [mul_le_of_le_one_left (add_pos hv hw).le H.toGood.b₁]
  have h₆ := mul_le_mul_of_nonneg_left h₅ hm
  have h₇ : (2-d.U)*q ≥ (1-d.a)*q :=
    mul_le_mul_of_nonneg_right (by unfold U;linarith [H.toGood.b₁]) (H.slo.trans H.shi)
  have h₈ := mul_lt_mul_of_pos_right H.large H.sp
  unfold m at h₃ h₄ h₆
  linarith only [h₁,h₂,h₃,h₄,h₆,h₈,mul_le_mul_of_nonneg_right h₇ H.slo]

