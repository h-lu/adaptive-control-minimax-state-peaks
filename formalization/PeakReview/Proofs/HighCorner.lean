module

public import PeakReview.Proofs.AffineCorner

/-! The analytic corner of Appendix B.1, including both signs and the common boundary. -/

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

theorem Tiny.small_rate (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s) (hm : μ p ≤ 51/50) :
    p.htest := by
  apply h.first_test hy
  linarith only [mul_le_mul_of_nonneg_right hm h.gap.1.le,h.rates.2.2.2,h.gap.2.1,
    h.d.f01.2,h.d.e01.2,h.d.af]

theorem Tiny.small_a (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s) (ha : p.a ≤ 123/125) :
    p.htest := by
  apply h.first_test hy
  linarith only [h.slight.1,h.gap.2.1,h.fs,h.es,ha]

theorem Tiny.other_sign (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hm : 51/50 ≤ μ p) (ha : p.a*p.s*μ p ≤ 1+4/3*decay p.f p.e) : p.htest := by
  apply h.small_a hy
  by_contra! he
  have hs := mul_le_mul_of_nonneg_right hm h.gap.1.le
  have h₁ := mul_le_mul_of_nonneg_left hm (mul_nonneg h.d.a0 (s0 p))
  have h₂ := mul_le_mul_of_nonneg_right he.le (s0 p)
  linarith only [hs,h₁,h₂,ha,h.rates.2.2.2,h.gap.2.2]

theorem Tiny.same_sign (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hm : 51/50 ≤ μ p) (hr : p.r ≤ C₂ p+635/1000*p.v) : p.htest := by
  apply h.second_test hy hr
  have he : 0 ≤ 1/20*p.f-133/100*decay p.f p.e := by linarith [h.fs,h.gap.2.2]
  linarith only [h.rates.2.2.2,mul_nonneg he (sub_nonneg.mpr hm),h.gap.2.1,h.es,h.fs]

theorem highCorner : Claim.highCorner := by
  intro p hp _ hy ho
  have hd := data hp
  rcases le_or_gt p.s 1 with hs|hs
  · exact hd.high_small hs hy
  have he := le_min_iff.mp (ho.resolve_left hs.not_ge)
  have h : Tiny p := ⟨hd,he.1,he.2,hs⟩
  rcases le_total p.v (3/4) with hv|hv
  · exact hd.low_v h.size_s hv
  rcases le_total (μ p) (51/50) with hm|hm
  · exact h.small_rate hy hm
  exact (h.second_line hv).elim (h.same_sign hy hm) (h.other_sign hy hm)

