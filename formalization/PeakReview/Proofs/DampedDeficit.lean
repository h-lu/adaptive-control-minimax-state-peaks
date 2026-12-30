module

public import PeakReview.Proofs.NegativeLoss

/-! The damped gain controls the remaining excess by the noise slack and a projection correction. -/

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

theorem lam_one (H : d.Negative l) : l < 1 :=
  H.lam_lt.trans_le (H.hot.τ_le.trans ((sub_le_self _ H.a).trans H.toGood.b₁))

theorem damped_formula (H : d.Negative l) (hm : d.M ≤ 2) :
    l = clip (d.X/d.Z * max (1-(1-d.Z+d.T)/min d.X d.R) 0) := by
  have ht : |d.t| < |d.Z| := by rw [abs_of_neg H.opposite,abs_of_pos H.zp];exact H.dominant
  rw [H.law hm H.ratios ht,damped,abs_of_pos (sub_pos.mpr ht),abs_of_neg H.opposite,
    abs_of_pos H.zp,abs_of_pos H.Xp,abs_of_neg (neg_pos.mp H.Rp),sub_sub_eq_add_sub]
  unfold T R
  ring_nf

theorem damped_bound (H : d.Negative l) (hm : d.M ≤ 2) :
    d.Z*(d.τ-l) ≤ -d.E*(d.Z-d.T)-d.w + d.X*((1-d.Z+d.T)/min d.X d.R) := by
  have hg : d.X/d.Z*(1-(1-d.Z+d.T)/min d.X d.R) ≤ l := by
    have h := H.lam_one
    rw [H.damped_formula hm,clip,max_lt_iff,min_lt_iff] at h
    rw [H.damped_formula hm,clip,min_eq_right ((h.2.resolve_left (lt_irrefl _)).le)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_pos H.Xp H.zp).le).trans (le_max_right _ _)
  have h₁ : d.X*(1-(1-d.Z+d.T)/min d.X d.R) ≤ l*d.Z := by
    rw [div_mul_eq_mul_div] at hg
    exact (div_le_iff₀ H.zp).mp hg
  have h₂ : d.τ ≤ d.h-d.E := by unfold τ c E;linarith [(abs_le.mp H.f).2]
  have hx : d.X = d.h*d.Z-d.m*d.T+d.w := by unfold X T;ring
  linarith [mul_le_mul_of_nonneg_right h₂ H.zp.le,
    mul_le_mul_of_nonneg_right (abs_le.mp H.m).2 H.Tp.le]

theorem short_gap (H : d.Negative l) (hm : d.M ≤ 2) :
    d.Z*(d.τ-l) ≤ d.ω+d.ρ-(d.Z-d.T) ∨
    (d.Z*(d.τ-l)-(d.ω+d.ρ))*(d.a*d.X+d.μ) ≤ -(d.r*d.X+d.μ) := by
  have hh := H.damped_bound hm
  have hp : 0 < d.Z-d.T := sub_pos.mpr H.dominant
  have he : d.ω+d.ρ = 1-d.w := by unfold ω W;ring
  rw [he]
  rcases le_total d.X d.R with h|h
  · left
    rw [min_eq_left h,mul_div_cancel₀ _ H.Xp.ne'] at hh
    linarith [mul_nonneg H.toGood.E₀ hp.le]
  right
  rw [min_eq_right h,←mul_div_assoc] at hh
  have h₁ : d.Z*(d.τ-l)+d.w ≤ d.X*(1-d.Z+d.T)/d.R := by
    linarith [mul_nonneg H.toGood.E₀ hp.le]
  have h₂ := mul_le_mul_of_nonneg_right ((le_div_iff₀ H.Rp).mp h₁) H.b
  have h₃ : d.b*(1-d.Z+d.T) ≤ d.a-d.r := by
    rw [rT];linarith [le_mul_of_one_le_right (sub_nonneg.mpr H.hot.lt.le) H.Z.le]
  rw [←H.mass]
  linarith [H.mass,mul_le_mul_of_nonneg_left h₃ H.Xp.le]

