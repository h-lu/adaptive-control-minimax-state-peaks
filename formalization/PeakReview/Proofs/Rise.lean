module

public import PeakReview.Proofs.EliminateRow

/-! Bounding the weighted successor when both slopes in the new transverse radius are nonnegative. -/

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

theorem Data.quarter (h : Data p) : 3/4 ≤ 1/p.D := by
  rw [le_div_iff₀ h.pos];linarith [h.top]

theorem Data.U0 (h : Data p) : 0 ≤ p.U := div_nonneg (abs_nonneg _) h.pos.le

theorem Data.rise (h : Data p) (hp : p.high) :
    p.a*p.U+p.b*p.V ≤
      p.a*(1/p.D+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.e*p.v))+p.e*(1/p.D+p.r) := by
  have hb := mul_le_mul_of_nonneg_right h.be (v0 p)
  have hm : max (p.a*p.s) (p.e*p.v) ≤ max (p.a*p.s) (p.b*p.v)+(p.e-p.b)*p.v := by
    exact max_le (by linarith [le_max_left (p.a*p.s) (p.b*p.v)])
      (by linarith [le_max_right (p.a*p.s) (p.b*p.v)])
  unfold Trial.high at hp
  linarith only [mul_le_mul_of_nonneg_left h.clip h.a0,mul_le_mul_of_nonneg_left h.transverse h.b0,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h.be),mul_le_mul_of_nonneg_left hm h.a0]

theorem Data.relax (h : Data p) (hp : p.high) (hq : q ≤ 1/p.D) :
    p.excess ≤ p.a*(q+p.f*p.s+p.e*p.v-2*max (p.a*p.s) (p.e*p.v))+p.e*(q+p.r)-(2+2*q) := by
  unfold Trial.excess
  have hh := mul_nonneg (show 0 ≤ 2-p.a-p.e by linarith [h.a1,h.e01.2]) (sub_nonneg.mpr hq)
  rw [show (2:ℝ)/p.D=2*(1/p.D) by ring]
  linarith only [h.rise hp,hh]

theorem endpoints {x y : ℝ} (hx : q ≤ x) (hy : x ≤ y)
    (hl : (q+s)*(q+r) ≤ (2+2*q)*(2*t)) (hu : (y+s)*(y+r) ≤ (2+2*y)*(2*t)) :
    (x+s)*(x+r) ≤ (2+2*x)*(2*t) := by
  rcases (hx.trans hy).eq_or_lt with he|he
  · rwa [le_antisymm hx (he ▸ hy : x ≤ q) |>.symm]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)) (sub_pos.mpr he).le]

theorem Data.big (h : Data p) (hp : p.high) (hy : 3/4+p.f*p.s ≤ p.e*p.v)
    (h₁ : p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s) ≤ 2)
    (h₂ : (p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r) ≤ 7) : p.excess ≤ 0 := by
  rcases le_total (p.e*p.v-p.f*p.s) (1/p.D) with he|he
  · apply (h.relax hp he).trans
    linarith only [h₁,mul_le_mul_of_nonneg_left (le_max_right (p.a*p.s) (p.e*p.v)) h.a0]
  have hv : 0 < p.v := by
    linarith [mul_le_of_le_one_left (v0 p) h.e01.2,mul_nonneg h.f01.1 (s0 p)]
  have hj := endpoints (s := p.f*p.s+p.e*p.v) (t := p.v) (r := p.r) h.quarter he
    (by
      have hb := mul_le_mul_of_nonneg_right h₂ hv.le
      rw [mul_right_comm,add_mul,div_mul_cancel₀ _ hv.ne'] at hb
      linarith)
    (by linarith only [mul_le_mul_of_nonneg_right h₁ hv.le])
  have hc : p.U ≤ 1/p.D+p.f*p.s+p.e*p.v-2*(p.b*p.v) := by
    linarith only [h.clip,le_max_right (p.a*p.s) (p.b*p.v)]
  unfold Trial.high at hp
  rw [Trial.excess,sub_nonpos,show (2:ℝ)/p.D=2*(1/p.D) by ring]
  apply le_of_mul_le_mul_right _ (show 0 < 2*p.v by positivity)
  linarith only [hj,mul_nonneg (h.U0.trans hc) (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left hc (mul_nonneg h.a0 hv.le),
    mul_le_mul_of_nonneg_left h.transverse (mul_nonneg h.b0 hv.le)]

theorem Data.rising (h : Data p) (hp : p.high)
    (h₁ : p.e*p.v ≤ 3/4+p.f*p.s → p.htest)
    (h₂ : 3/4+p.f*p.s ≤ p.e*p.v → p.e*p.r-(2-p.e)*(p.e*p.v-p.f*p.s) ≤ 2 ∧
      (p.e+(3/4+p.f*p.s)/p.v)*(3/4+p.r) ≤ 7) : p.excess ≤ 0 := by
  rcases le_total (p.e*p.v) (3/4+p.f*p.s) with hy|hy
  · have hh := h₁ hy
    unfold Trial.htest at hh
    linarith only [hh,h.relax hp h.quarter]
  exact h.big hp hy (h₂ hy).1 (h₂ hy).2

