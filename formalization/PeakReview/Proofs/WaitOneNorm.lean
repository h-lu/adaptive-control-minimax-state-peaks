module

public import PeakReview.Proofs.WaitBudget

/-! The sum-of-magnitudes test by a polynomial decomposition on the closed parameter square. -/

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

theorem Good.abs_g (H : d.Good) :
    d.g ≤ d.U*(|d.X|+|d.Y|)-d.a*(d.a*|d.X|+d.b*|d.Y|) := by
  have h₁ : d.h*d.X+d.m*d.Y ≤ (1-d.a)*|d.X|+d.E*|d.Y| := by
    apply (le_abs_self _).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right H.h (abs_nonneg _))
      (mul_le_mul_of_nonneg_right H.m (abs_nonneg _))
  have h₂ : d.e*d.X+d.f*d.Y ≤ |d.X|+|d.Y| := by
    apply (le_abs_self _).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) H.e)
      (mul_le_of_le_one_left (abs_nonneg _) H.f)
  unfold g U
  unfold E at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ H.a,mul_le_mul_of_nonneg_left h₂ H.b]

namespace Excess

theorem gap (H : d.Excess q) :
    2*(d.U^2-2*d.a^2*d.b)-q*d.a^2 ≤ d.U*(2+(2-d.U)*q) := by
  have hl := mul_le_mul_of_nonneg_right H.qlo
    (add_nonneg (sq_nonneg d.a) (mul_nonneg H.toGood.U₀ H.mass))
  have h₁ := mul_nonneg H.b (sq_nonneg (2*d.a-1))
  have h₂ := mul_nonneg (sub_nonneg.mpr H.toGood.b₁)
    (add_nonneg (mul_nonneg H.a (show 0 ≤ 6-4*d.a by linarith [H.toGood.a₁]))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) H.b))
  unfold U at hl ⊢
  linarith

theorem sum (H : d.Excess q) (hx : |d.X|+|d.Y| ≤ 2) : False := by
  have hh := H.hot
  have hy : d.a*|d.X|-d.s ≤ d.b*|d.Y| := by
    have hr := abs_sub d.s (d.b*d.Y)
    rw [show d.s-d.b*d.Y = d.a*d.X by rw [s,add_sub_cancel_right],abs_mul,abs_mul,
      abs_of_nonneg H.a,abs_of_nonneg H.b,abs_of_nonneg H.slo] at hr
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hy (mul_nonneg H.a (sub_nonneg.mpr hh.lt.le))
  have h₂ := mul_le_mul_of_nonneg_left H.toGood.abs_g H.toGood.U₀
  have hp : 0 ≤ d.U^2-2*d.a^2*d.b := by
    unfold U
    nlinarith [mul_le_of_le_one_right (sq_nonneg d.a) H.toGood.b₁,
      mul_le_mul_of_nonneg_left hh.lt.le H.a]
  have h₃ := mul_le_mul_of_nonneg_left hx hp
  have h₄ := mul_le_mul_of_nonneg_left H.half.le (sq_nonneg d.a)
  have h₅ := mul_lt_mul_of_pos_left H.large (add_pos_of_nonneg_of_pos H.a hh.bp)
  have hg := H.gap
  unfold U at h₂ h₃ h₅ hg
  linarith

