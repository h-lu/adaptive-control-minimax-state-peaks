module

public import PeakReview.Proofs.Rise

/-! The change of slope at the smaller of the two clipped widths. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Plane

variable {D s t a b c R : ℝ} {u x y z d : Point} {i j : Fin 2} {K : Policy 2}

namespace Coeff

variable {q L H ε f e g h m r : ℝ} {v w : Point}

variable {p : Trial} {T : Tape} {k l : ℕ} {σ : ℝ}

structure Fall (p : Trial) (q : ℝ) : Prop where
  d : Data p
  low : ¬p.high
  pos : 0 < q
  below : q ≤ 1/p.D

theorem Fall.strict (h : Fall p q) : q+p.r < 2*p.a*p.v :=
  lt_of_le_of_lt (by linarith [h.below]) (lt_of_not_ge h.low)

theorem Fall.apos (h : Fall p q) : 0 < p.a := by
  by_contra! he
  linarith [h.strict,h.pos,h.d.support.1,mul_nonpos_of_nonpos_of_nonneg he (v0 p)]

theorem Fall.vpos (h : Fall p q) : 0 < p.v := by
  by_contra! he
  linarith [h.strict,h.pos,h.d.support.1,mul_nonpos_of_nonneg_of_nonpos h.apos.le he]

theorem Fall.ratio (h : Fall p q) : 0 < p.R q ∧ p.R q < 2*p.a :=
  ⟨div_pos (add_pos_of_pos_of_nonneg h.pos h.d.support.1) h.vpos,(div_lt_iff₀ h.vpos).mpr h.strict⟩

theorem Fall.excess (h : Fall p q) :
    p.excess ≤ p.a*(p.W q+q)-2-2*q-(2-p.a-p.b)*(1/p.D-q) := by
  rw [Trial.excess,Trial.W,mul_add,mul_add,mul_div_cancel₀ _ h.apos.ne',
    mul_assoc p.b p.v,Trial.R,mul_div_cancel₀ _ h.vpos.ne',show (2:ℝ)/p.D=2*(1/p.D) by ring]
  linarith only [mul_le_mul_of_nonneg_left h.d.transverse h.d.b0]

theorem fall_min {X K : ℝ} (ha : 0 < a) (hr : 0 < R) (hr' : R ≤ 2*a) (hk : X ≤ K) :
    X*R/a-2*max (a*s) X ≤ R*min s (K/a)-2*a*s := by
  rw [mul_min_of_nonneg _ _ hr.le,le_sub_iff_add_le,le_min_iff]
  constructor
  · apply le_of_mul_le_mul_right _ ha
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (a*s) X) hr.le
    have h₂ := mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr (le_max_left (a*s) X))
    linarith only [h₁,h₂,div_mul_cancel₀ (X*R) ha.ne']
  apply le_of_mul_le_mul_right _ ha
  rw [mul_assoc R (K/a),div_mul_cancel₀ K ha.ne']
  linarith only [div_mul_cancel₀ (X*R) ha.ne',mul_le_mul_of_nonneg_left hk hr.le,
    mul_le_mul_of_nonneg_left (le_max_left (a*s) X) ha.le]

theorem Fall.min_bound (h : Fall p q) :
    p.W q ≤ p.e*p.v+(1-2*p.a)*p.s+p.R q*min p.s (p.e*p.v/p.a) := by
  have hb := mul_le_mul_of_nonneg_right h.d.be h.vpos.le
  rw [Trial.W]
  linarith only [h.d.clip,fall_min (s := p.s) h.apos h.ratio.1 h.ratio.2.le hb,
    mul_le_of_le_one_left (s0 p) h.d.f01.2]

theorem Fall.safe (h : Fall p q) : p.W q ≤ p.f*p.s+p.e*p.v := by
  have he : p.b*p.v*p.R q/p.a ≤ 2*(p.b*p.v) := by
    rw [div_le_iff₀ h.apos]
    linarith only [mul_le_mul_of_nonneg_left h.ratio.2.le (mul_nonneg h.d.b0 h.vpos.le)]
  rw [Trial.W]
  linarith only [h.d.clip,he,le_max_right (p.a*p.s) (p.b*p.v)]

