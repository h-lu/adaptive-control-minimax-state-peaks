module

public import PeakReview.Proofs.Compute
public import PeakReview.Proofs.Extend

/-! Theorem 7.2, transfer of the effective, algebraic limit to the infinite game. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem of_finite_limit (hn : 2 ≤ n) {c : ℝ}
    (h : Tendsto (Logic.val n (horizon n)) atTop (𝓝 c)) : common n c := by
  have hn' : 1 ≤ n := by omega
  refine ⟨fun D hD => ⟨gamma_finite hn' hD,Logic.V_finite hn' _ hD⟩,?_,h⟩
  have hρ : Tendsto (fun D : ℝ => 1 + factor n / D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_id.const_div_atTop (factor n))
  have h' : Tendsto (fun D => (1 + factor n / D) * Logic.val n (horizon n) D) atTop (𝓝 c) :=
    by simpa only [one_mul] using hρ.mul h
  obtain ⟨d,hd,he⟩ := horizonComparison n hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
  · filter_upwards [eventually_ge_atTop d] with D hD
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (he D hD).2.2.1 (he D hD).1) (pow_nonneg (hd.le.trans hD) _)
  filter_upwards [eventually_ge_atTop d] with D hD
  have hp := hd.trans_le hD
  have hρ' := show 0 ≤ 1 + factor n / D from
    add_nonneg zero_le_one (div_nonneg (factor_pos n).le hp.le)
  have hv := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Logic.V_finite hn' _ hp.le)) (he D hD).2.1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hρ'] at hv
  rw [Logic.val,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hv (pow_nonneg hp.le _)

theorem effectiveLimit : Claim.effectiveLimit := by
  obtain ⟨compute,hc,h⟩ := Logic.finiteLeading
  refine ⟨compute,hc,?_⟩
  intro n hn
  obtain ⟨c,hv,ha,hs⟩ := h n hn
  exact ⟨c,of_finite_limit hn hv,ha,hs⟩

