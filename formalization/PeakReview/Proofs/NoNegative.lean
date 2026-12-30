module

public import PeakReview.Proofs.CancelLong

/-! The long-range envelope excludes the last negative-projection case. -/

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

theorem linear_cap (H : d.Negative l) :
    d.trial ≤ env d.a d.b d.ρ+(d.h*d.f+d.W*d.f*d.p)*d.r := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp H.h).2
    (add_nonneg H.b (mul_nonneg H.Wn H.a))
  have hm : -d.m*(1+d.W*d.k) ≤ d.E*(1+d.W) :=
    mul_le_mul ((neg_le_abs _).trans H.m) (add_le_add_right
      (mul_le_of_le_one_right H.Wn H.kle) _) (add_nonneg zero_le_one (mul_nonneg H.Wn H.kp))
      H.toGood.E₀
  have he : -(d.m*d.e*d.r) ≤ d.E*d.ρ := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) H.e).trans H.m)
      (abs_nonneg _)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left H.phalf H.Wn)
    (add_le_add_right H.phalf (d.a*d.W+d.b)) (add_nonneg
      (add_nonneg (mul_nonneg H.a H.Wn) H.b) H.pp.le) (mul_nonneg H.Wn (by norm_num))
  have ht := mul_le_mul_of_nonneg_left H.phalf (sub_nonneg.mpr H.hot.lt.le)
  have h₁ := mul_le_mul_of_nonneg_left hm H.a
  unfold trial env
  unfold E at he h₁
  unfold W at hh hp h₁ ⊢
  linarith

theorem impossible (H : d.Negative l) : False := by
  have hρ : 0 ≤ d.ρ := abs_nonneg _
  have hh := H.cancel.trans_le H.linear_cap
  rcases lt_or_ge d.r 0 with hr|hr
  · have h₁ : d.b ≤ 2*d.a+d.ρ := by rw [ρ,abs_of_neg hr];linarith [H.r_cap]
    have h₂ := env_neg H.a H.a_half H.toGood.b₁ hρ H.rho_half h₁
    have h₃ := mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg (mul_nonneg H.hot.hp.le H.hot.fp.le)
        (mul_nonneg (mul_nonneg H.Wn H.hot.fp.le) H.pp.le)) hr.le
    linarith
  have he : d.r = d.ρ := (abs_of_nonneg hr).symm
  have h₁ : d.b ≤ 2*d.a-d.ρ := by rw [←he];linarith [H.r_cap]
  have h₂ := env_pos H.a H.a_half hρ H.rho_half h₁
  have hf := (abs_le.mp H.f).2
  have h₃ := (mul_le_of_le_one_right H.hot.hp.le hf).trans (abs_le.mp H.h).2
  have h₄ := mul_le_mul (mul_le_of_le_one_right H.Wn hf) H.phalf H.pp.le H.Wn
  rw [he] at hh
  apply hh.not_ge
  apply le_trans _ h₂
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ hρ
  unfold W at h₄ ⊢;linarith

end Negative

theorem Concern.positive (H : d.Concern l) :
    0 < d.s ∧ 2+d.c*d.s < d.g ∧ 0 < d.Bx :=
  H.zero_sign.resolve_right (fun h => Negative.impossible ⟨H,h.1⟩)

