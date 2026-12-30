module

public import PeakReview.Proofs.DecayStep

/-! Loss of transverse support from the previous observation. -/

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

variable {M N Y Z : ℝ}

theorem Data.mean_loss (h : Data p) : p.v-1 ≤ (1-p.H)*p.m+(1-p.G)*p.nMag := by
  linarith only [h.before.2.2.1,h.before.2.2.2,h.Jsum]

theorem Data.joint_loss (h : Data p) :
    p.s+p.v-2 ≤ 2*(1-p.H)*p.m+2*(1-p.e)*p.nMag := by
  linarith only [h.before.2.1,h.before.2.2.2,h.Lsum,h.Jsum]

theorem Data.weak_loss (h : Data p) (hq : 0 ≤ q) (hm : q*p.m ≤ p.s) (hn : q*p.nMag ≤ p.v) :
    q*(p.v-1) ≤ slack p := by
  linarith only [mul_le_mul_of_nonneg_left h.mean_loss hq,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.H01.2),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h.G01.2),h.loss]

theorem Data.both_loss (h : Data p) (hq : 0 ≤ q) (hm : q*p.m ≤ p.s) :
    q*(p.s+p.v-2-2*(1-p.e)*p.nMag) ≤ 2*slack p := by
  linarith only [mul_le_mul_of_nonneg_left h.joint_loss hq,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.H01.2),
    mul_nonneg (sub_nonneg.mpr h.G01.2) (v0 p),h.loss]

theorem Data.deduct (h : Data p) :
    2*p.m*slack p ≥ p.s*(p.s+p.v-2-2*(1-p.e)*p.nMag) := by
  linarith only [mul_le_mul_of_nonneg_left h.joint_loss (s0 p),
    mul_le_mul_of_nonneg_left h.loss (m0 p),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h.G01.2) (v0 p)) (m0 p)]

theorem Data.higher_loss (h : Data p) (hm : p.m ≤ M) (hn : p.nMag ≤ N)
    (hs : s ≤ p.s) (ht : t ≤ p.v) (he : e ≤ p.e) (hs0 : 0 ≤ s) (hM : 0 < M) :
    s*(s+t-2-2*(1-e)*N)/(2*M) ≤ slack p := by
  have h₁ := mul_le_mul (sub_le_sub le_rfl he : 1-p.e ≤ 1-e) hn (n0 p)
    (sub_nonneg.mpr (he.trans h.e01.2))
  rw [div_le_iff₀ (by positivity : 0 < 2*M)]
  rcases le_total (s+t-2-2*(1-e)*N) 0 with hh|hh
  · exact (mul_nonpos_of_nonneg_of_nonpos hs0 hh).trans (mul_nonneg h.slack0 (by positivity))
  have h₂ := mul_le_mul hs (show s+t-2-2*(1-e)*N ≤ p.s+p.v-2-2*(1-p.e)*p.nMag by
    linarith) hh (s0 p)
  linarith only [h.deduct,mul_le_mul_of_nonneg_left hm h.slack0,h₂]

theorem rate_cap (hM : 0 < M) (hN : 0 < N) (hm : p.m ≤ M) (hn : p.nMag ≤ N)
    (hs : s ≤ p.s) (ht : t ≤ p.v) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    0 ≤ min (s/M) (t/N) ∧ min (s/M) (t/N)*p.m ≤ p.s ∧ min (s/M) (t/N)*p.nMag ≤ p.v := by
  have hq := le_min (div_nonneg hs0 hM.le) (div_nonneg ht0 hN.le)
  exact ⟨hq,(mul_le_mul_of_nonneg_left hm hq).trans
    (((le_div_iff₀ hM).mp (min_le_left _ _)).trans hs),
    (mul_le_mul_of_nonneg_left hn hq).trans (((le_div_iff₀ hN).mp (min_le_right _ _)).trans ht)⟩

