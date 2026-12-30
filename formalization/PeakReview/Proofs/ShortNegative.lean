module

public import PeakReview.Proofs.DampedDeficit

/-! Exclude a negative projection in the short range for both signs of the preceding projection. -/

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

theorem ZK (H : d.Negative l) : d.Z*d.K < d.Z*(d.τ-l)*d.μ := by
  rw [mul_assoc];exact mul_lt_mul_of_pos_left H.deficit H.zp

theorem charge (H : d.Negative l) (hm : d.M ≤ 2) :
    d.μ*d.ω ≤ d.U*d.ω ∧ d.U*d.ω +
      (if d.r < 0 then d.C₀ else 2*d.a*d.b)*d.ρ ≤ d.K :=
  ⟨mul_le_mul_of_nonneg_right (H.μle.trans (H.short hm).2.1.le) H.ωn,
    H.lower (H.short hm).2.2.le le_rfl⟩

theorem nonneg_r (H : d.Negative l) (hm : d.M ≤ 2) (hr : 0 ≤ d.r) : False := by
  have hρ : d.ρ ≤ d.Z-d.T := by
    rw [ρ,abs_of_nonneg hr,rT]
    have hh := mul_le_mul_of_nonneg_right H.hot.lt.le H.zp.le
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr H.dominant.le) H.toGood.b₁]
  have h : d.Z*(d.τ-l) ≤ d.ω := by
    rcases H.short_gap hm with h|h
    · linarith
    have h₁ : d.ρ*(d.a*d.X+d.μ) ≤ d.r*d.X+d.μ := by
      rw [ρ,abs_of_nonneg hr,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left H.Xp.le H.toGood.a₁) hr)
        (mul_le_of_le_one_left H.μp.le (abs_le.mp H.toGood.r₁).2)
    apply le_of_mul_le_mul_right _ (add_pos_of_nonneg_of_pos (mul_nonneg H.a H.Xp.le) H.μp)
    linarith
  obtain ⟨h₁,h₂⟩ := H.charge hm
  rw [ite_eq_right hr.not_gt] at h₂
  have h₃ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two H.a) H.b)
    (show 0 ≤ d.ρ from abs_nonneg _)
  linarith [H.ZK,mul_le_mul_of_nonneg_right h H.μp.le,le_mul_of_one_le_left H.Kn H.Z.le]

theorem neg_r (H : d.Negative l) (hm : d.M ≤ 2) (hr : d.r < 0) : False := by
  obtain ⟨h₁,h₂⟩ := H.charge hm
  rw [ite_eq_left hr] at h₂
  have hρ : 0 ≤ d.ρ := abs_nonneg _
  have h₃ : d.ω+d.ρ < d.Z*(d.τ-l) := by
    by_contra! hn
    linarith [H.ZK,mul_le_mul_of_nonneg_right hn H.μp.le,le_mul_of_one_le_left H.Kn H.Z.le,
      mul_le_mul_of_nonneg_right (H.μle.trans (by linarith [H.C_one] : 1/2 ≤ d.C₀)) hρ]
  have h₄ := (H.short_gap hm).resolve_left (by linarith [H.dominant])
  have h₅ := mul_nonneg (sub_nonneg.mpr h₃.le) (mul_nonneg H.a H.Xp.le)
  have h₆ : d.ρ ≤ d.μ := (H.rho hr).trans H.Kμ.le
  have h₇ : d.r = -d.ρ := by rw [ρ,abs_of_neg hr,neg_neg]
  rw [h₇] at h₄
  have hx : d.X ≤ d.C₀*d.Z+d.W := by
    have h := H.basic
    have hh := mul_le_mul_of_nonneg_left H.dominant.le H.toGood.E₀
    have hv := mul_le_mul_of_nonneg_right H.C_two H.zp.le
    unfold E at h hh;unfold U at hv
    linarith [show d.w ≤ d.W from (abs_le.mp H.w).2]
  have hw := mul_le_mul_of_nonneg_right h₆ H.Wn
  have ht := mul_le_mul_of_nonneg_left hx hρ
  unfold W at hw ht
  linarith only [H.ZK,h₁,h₄,h₅,hw,ht,mul_le_mul_of_nonneg_left h₂ H.zp.le,
    le_mul_of_one_le_left (mul_nonneg H.toGood.U₀ H.ωn) H.Z.le]

theorem long (H : d.Negative l) : 2 < d.M := by
  by_contra! hm
  rcases lt_or_ge d.r 0 with h|h
  · exact H.neg_r hm h
  exact H.nonneg_r hm h

