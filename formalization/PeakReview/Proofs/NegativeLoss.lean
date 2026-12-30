module

public import PeakReview.Proofs.NegativeIssue

/-! A strengthened loss for negative r forces strict dominance of the first coordinate. -/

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

namespace Negative

theorem hf (H : d.Negative l) : d.E ≤ d.h*d.f := by
  have hh := H.excess
  unfold τ c at hh
  unfold E
  linarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp H.toGood.h₁).2)
    (sub_nonneg.mpr (abs_le.mp H.f).2)]

theorem C_one (H : d.Negative l) : 1 ≤ d.C₀ := by
  have h₁ := mul_le_mul H.hot.hlo.le H.hot.flo.le (add_nonneg H.toGood.E₀ H.a) H.hot.hp.le
  have h₂ := mul_nonneg H.a H.b
  unfold E at h₁
  unfold C₀
  linarith [sq_nonneg (1-d.b)]

theorem C_two (H : d.Negative l) : 2-d.U ≤ d.C₀ := by
  have hh := H.hf
  unfold E at hh
  unfold U C₀
  linarith [mul_nonneg H.a H.b]

theorem lower {v : ℝ} (H : d.Negative l) (hv : 0 ≤ v) (hw : d.w ≤ v) :
    d.U*(d.W-v) + (if d.r < 0 then d.C₀ else 2*d.a*d.b)*d.ρ ≤ d.K := by
  have h₁ := (mul_le_mul_of_nonneg_left hw H.first_coeff.le).trans
    (mul_le_mul_of_nonneg_right (abs_le.mp H.toGood.col).2 hv)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp H.y).2 H.second_coeff.le
  have h₃ := (abs_le.mp H.toGood.row).2
  have h₄ := mul_nonneg (mul_nonneg (sub_nonneg.mpr H.toGood.a₁) H.toGood.E₀) H.Wn
  have h₅ : d.m*d.e ≤ d.E := (le_abs_self _).trans ((abs_mul ..).le.trans
    ((mul_le_of_le_one_right (abs_nonneg _) H.e).trans H.m))
  unfold K L
  unfold U at h₁ ⊢
  unfold W ρ at h₄ ⊢
  split
  · next hr =>
    have h₆ := mul_le_mul_of_nonpos_right h₅ hr.le
    rw [abs_of_neg hr] at h₄ ⊢
    unfold E at h₄ h₆;unfold C₀
    linarith
  next hr =>
    have h₆ := mul_le_mul_of_nonneg_right (abs_le.mp H.toGood.det).2 (le_of_not_gt hr)
    rw [abs_of_nonneg (le_of_not_gt hr)] at h₄ ⊢
    unfold E at h₄
    linarith

theorem rho (H : d.Negative l) (hr : d.r < 0) : d.ρ ≤ d.K := by
  have h := H.lower H.Wn (abs_le.mp H.w).2
  rw [sub_self,mul_zero,zero_add,ite_eq_left hr] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) H.C_one).trans h

theorem dominant (H : d.Negative l) : d.T < d.Z := by
  by_contra! ht
  have h₁ := mul_le_mul_of_nonneg_left ht H.b
  have h₂ := le_mul_of_one_le_right (sub_nonneg.mpr H.hot.lt.le) H.Z.le
  have hr : d.r < 0 := by rw [rT];linarith [H.hot.lt]
  have h₃ := H.rho hr
  rw [ρ,abs_of_neg hr,rT] at h₃
  linarith [H.small,mul_le_of_le_one_right (sub_nonneg.mpr H.hot.lt.le)
    (H.μle.trans (by norm_num : (1:ℝ)/2 ≤ 1))]

theorem max_Z (H : d.Negative l) : d.M = d.Z := H.max_eq.trans (max_eq_left H.dominant.le)

