module

public import PeakReview.Proofs.Dimension
public import PeakReview.Proofs.JointLower

/-! Theorem 6.2 for the genuine minimax value in all three regimes. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open Real Joint

theorem gaussian_lower {D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) :
    1+exp (-3*(n:ℝ))*√(n.factorial)*D^n ≤ (gamma n D).toReal := by
  have h := ENNReal.toReal_mono (gamma_finite hn hD) (dimension n hn D hD).1
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

theorem slopes {D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) (h : 1 ≤ n*D) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → k * (log (n*D/√k) - 5) ≤ log (gamma n D).toReal := by
  intro k hk hkn
  have hb := grouped_size hk hkn hD
  have hd : 0 < ↑(n/k : ℕ)*D := by
    by_contra! h0
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2*k) h0
    linarith
  apply grouped_log hk hd (zero_lt_one.trans_le h) hb
  exact (gaussian_lower hk hd.le).trans
    (ENNReal.toReal_mono (gamma_finite hn hD) (gamma_group k hk hkn hD))

theorem joint : Claim.joint := by
  refine ⟨lower,upper,lower_pos,upper_pos,?_⟩
  intro n hn D hD
  have ha : 0 ≤ n*D := by positivity
  have hl := gamma_lo hn hD
  have hg : 1 ≤ (gamma n D).toReal := by linarith
  obtain ⟨h1,h2⟩ := gamma_hi hn hD
  refine ⟨gamma_finite hn hD,hg,?_,?_,?_,fun h => ⟨gaussian_lower hn hD,sharp_upper hn hD h⟩⟩
  · rintro ⟨_,hs⟩
    obtain ⟨hb,hu⟩ := logsmall ha hs hl h2
    exact ⟨(mul_le_mul_of_nonneg_right lower_le ha).trans (by linarith),hu⟩
  · rintro ⟨hm,hs⟩
    have h := floor_estimate ha hs (loghalf hm hl) le_rfl (slopes hn hD hm)
    refine ⟨?_,logmid hm hl h2⟩
    unfold lower
    linarith [mul_nonneg (sq_nonneg c) (sq_nonneg ((n:ℝ)*D))]
  · intro hs
    have hm : 1 ≤ (n:ℝ)*D :=
      (show 1 ≤ √n from Real.one_le_sqrt.mpr (by exact_mod_cast hn)).trans hs
    exact ⟨lower_large hn hs (loghalf hm hl) (slopes hn hD hm),
      loglarge hn hs (zero_lt_one.trans_le hg) h1⟩

