module

public import PeakReview.Proofs.LongRange

/-! Shared estimates for positive and negative projection in both regressor ranges. -/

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

namespace Concern

theorem long (H : d.Concern l) (hm : 2 < d.M) : d.J ≤ 1 := by
  by_contra! hj
  obtain ⟨h₁,h₂⟩ := H.long_loss hm hj
  exact (h₁.trans_lt (H.defect.trans_le (mul_le_mul_of_nonneg_left H.sm H.excess.le))).not_ge
    (mul_le_mul_of_nonneg_right (H.hot.τ_le.trans h₂.le)
      ((abs_nonneg _).trans H.sm))

theorem short (H : d.Concern l) (hm : d.M ≤ 2) :
    d.X ≤ 2*(2-d.U)+d.w ∧ 1/2 < d.U ∧ 0 < d.w := by
  have hx : d.X ≤ 2*(2-d.U)+d.w := by
    have h := H.basic
    have h₁ := mul_le_mul_of_nonneg_left (H.zmax.trans hm) (sub_nonneg.mpr H.toGood.a₁)
    have h₂ := mul_le_mul_of_nonneg_left (H.tmax.trans hm) H.toGood.E₀
    unfold E at h h₂;unfold U;linarith
  refine ⟨hx,?_,?_⟩
  · by_contra! hu
    have hv : d.X ≤ 5-2*d.U := by linarith [(abs_le.mp H.toGood.w₁).2]
    nlinarith [H.largeX,mul_le_mul_of_nonneg_left hv H.toGood.U₀,H.toGood.U₀]
  by_contra! hw
  nlinarith [H.largeX,mul_le_mul_of_nonneg_left hx H.toGood.U₀,
    mul_nonpos_of_nonneg_of_nonpos H.toGood.U₀ hw,sq_nonneg (d.U-1)]

theorem weighted (H : d.Concern l) : (d.b-d.a)*d.Z ≤ d.b-d.r := by
  rw [rT]
  linarith [mul_le_mul_of_nonneg_left H.range.1.le H.b]

theorem r_le (H : d.Concern l) : d.r ≤ d.a := by
  linarith [H.weighted,le_mul_of_one_le_right (sub_nonneg.mpr H.hot.lt.le) H.Z.le]

theorem rneg (H : d.Concern l) : -1 ≤ d.r := (abs_le.mp H.toGood.r₁).1

theorem zero_sign (H : d.Concern l) :
    (0 < d.s ∧ 2+d.c*d.s < d.g ∧ 0 < d.Bx) ∨
    (d.s < 0 ∧ d.g < -2+d.c*d.s ∧ d.Bx < 0) := by
  have hg := H.zero
  have he := d.split_g H.hot.bp.ne'
  have hh := add_pos H.hot.hp H.hot.fp
  obtain ⟨hl,hu⟩ := abs_le.mp H.toGood.det₂
  have ht := H.toGood.c₀
  rcases H.s_ne.lt_or_gt with hs|hs
  · rw [abs_of_neg hs] at hg
    have hn : d.g < -2+d.c*d.s := by
      rcases lt_abs.mp hg with hg|hg <;> linarith [d.bare,
        mul_neg_of_pos_of_neg hh hs,mul_neg_of_pos_of_neg (zero_lt_one.trans_le ht) hs]
    exact .inr ⟨hs,hn,neg_of_mul_neg_left (by
      linarith [mul_le_mul_of_nonpos_right (abs_le.mp H.hot.Fx).2 hs.le] : d.Bx*d.X < 0) H.Xp.le⟩
  rw [abs_of_pos hs] at hg
  have hn : 2+d.c*d.s < d.g := by
    rcases lt_abs.mp hg with hg|hg <;> linarith [d.bare,mul_pos hh hs,
      mul_pos (zero_lt_one.trans_le ht) hs]
  exact .inl ⟨hs,hn,pos_of_mul_pos_left (by
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp H.hot.Fx).2 hs.le] : 0 < d.Bx*d.X) H.Xp.le⟩

