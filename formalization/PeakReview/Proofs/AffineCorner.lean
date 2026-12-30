module

public import PeakReview.Proofs.TinyWeights

/-! Maximizing the two affine pieces and the remaining quadratic in the radius. -/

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

variable {τ C : ℝ}

theorem Tiny.slope (h : Tiny p) (hτ : 55/100 ≤ τ) :
    p.a*(3/4+(p.f+τ-p.a)*p.s) ≤ p.f*(3/4+τ*p.s)-29/100*(p.f-p.a) := by
  have hl : 0 ≤ 3/4+(τ-p.a)*p.s-29/100 := by
    linarith only [mul_le_mul_of_nonneg_right hτ (s0 p),
      mul_le_of_le_one_left (s0 p) h.d.a1,h.size_s]
  linarith only [mul_nonneg (sub_nonneg.mpr h.d.af) hl]

theorem Tiny.combine (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hτ : 55/100 ≤ τ) (ht : τ ≤ 635/1000) (hc : C ≤ 147/100) (hr : p.r ≤ C+τ*p.v)
    (he : p.e*(3/4+C)+p.f*(3/4+τ*p.s)-29/100*(p.f-p.a) ≤ 7/2) : p.htest := by
  change leftTerm p+p.e*(3/4+p.r) ≤ 7/2
  have hb := mul_le_mul_of_nonneg_left hr h.d.e01.1
  rcases le_total p.a τ with ha|ha
  · have h₁ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hy)
    have h₂ := mul_le_mul ht (show 3/4+p.f*p.s ≤ 1761/1000 by
      linarith only [mul_le_of_le_one_left (s0 p) h.d.f01.2,h.size_s])
      (show 0 ≤ 3/4+p.f*p.s by linarith [mul_nonneg h.d.f01.1 (s0 p)]) (by norm_num)
    have h₃ := mul_le_of_le_one_left (show (0:ℝ) ≤ 3/4+147/100 by norm_num) h.d.e01.2
    linarith only [hb,h.d.left₁,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hc h.d.e01.1]
  have h₁ : leftTerm p+τ*(p.e*p.v) ≤ p.a*(3/4+(p.f+τ-p.a)*p.s) := by
    rcases le_total (p.a*p.s) (p.e*p.v) with hv|hv
    · linarith only [h.d.left₁,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)]
    linarith only [h.d.left₃,mul_nonneg
      (show 0 ≤ p.a+τ by linarith [h.d.a0]) (sub_nonneg.mpr hv)]
  linarith only [h₁,h.slope hτ,hb,he]

theorem Tiny.first_test (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hb : 127/100*(p.s-1) ≤ 13/10*(1-p.f)+14328/10000*(1-p.e)+29/100*(p.f-p.a)) :
    p.htest := by
  apply h.combine hy (by norm_num) (by norm_num) h.C₁bound.2 h.first_line
  have h₁ := mul_nonneg (sub_nonneg.mpr h.d.e01.2) (sub_nonneg.mpr h.C₁bound.1)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.d.f01.2) (sub_nonneg.mpr h.large.le)
  unfold C₁ at *
  linarith only [h₁,h₂,hb]

theorem Tiny.second_test (h : Tiny p) (hy : p.e*p.v ≤ 3/4+p.f*p.s)
    (hr : p.r ≤ C₂ p+635/1000*p.v)
    (hb : 133/100*(p.s-1) ≤ 1385/1000*(1-p.f)+1331/1000*(1-p.e)+1/20*(p.f*μ p-1)) :
    p.htest := by
  apply h.combine hy (by norm_num) (by norm_num) h.C₂bound.2 hr
  have h₁ := mul_nonneg (sub_nonneg.mpr h.d.e01.2) (sub_nonneg.mpr h.C₂bound.1)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.d.f01.2) (sub_nonneg.mpr h.large.le)
  unfold C₂ at *
  linarith only [h₁,h₂,hb,h.d.af]

