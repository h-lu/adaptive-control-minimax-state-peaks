module

public import PeakReview.Proofs.FourInputs
public import PeakReview.Proofs.ThreeRate

/-! Appendix F and the final coefficients in Theorem 1.3. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Lower.Four

variable {q r a b c R : ℝ} {s u x z v : Vec 4} {i j k l m : Fin 4}

theorem restore {D : ℝ} (hD : 0 < D) :
    D^(3+1)*target D⁻¹ = D+D^2+D^3+16*D^4 := by
  norm_num [target]
  field_simp
  ring

theorem lower (D : ℝ) (hD : 0 ≤ D) :
    ENNReal.ofReal (1+D+D^2+D^3+16*D^4) ≤ V 4 5 D := by
  rcases hD.eq_or_lt with hD|hD
  · subst D
    have h : 1 ≤ V 4 5 0 :=
      (V_one (by decide : 1 ≤ 4) le_rfl).symm.le.trans (value_mono _ _ (by decide : 1 ≤ 5))
    simpa using h
  refine le_iInf fun K => ?_
  obtain ⟨x,hx,h⟩ := demand_sorted (K [0]) (fun _ hu hp _ => sorted (inv_pos.mpr hD) hu hp)
  have hc := force_cost hD K hx h
  rw [restore hD] at hc
  simp only [add_assoc] at hc ⊢
  exact hc

end Lower.Four

theorem fourPair : Claim.fourPair := by
  intro D hD K
  obtain ⟨x,hx,h⟩ := Lower.demand_sorted (K [0])
    (fun _ hu hp _ => Lower.Four.sorted (inv_pos.mpr hD) hu hp)
  obtain ⟨A,w,hA,hw,hs⟩ := Lower.force_pair hD K hx h
  rw [Lower.Four.restore hD] at hs
  exact ⟨A,w,hA,hw,hs.2⟩

theorem lowDimensions : Claim.lowDimensions := by
  intro D hD
  exact ⟨(Lower.Three.lower D hD).1,(Lower.Three.lower D hD).2,Lower.Four.lower D hD⟩

theorem fixedLimits : Claim.fixedLimits := by
  obtain ⟨c,hc,_,_,hu⟩ := fixed_leading 4 (by decide)
  norm_num [H_five] at hu
  refine ⟨fixed_leading,common_two,common_three,c,hc,common_lb hc ?_,hu⟩
  intro D hD
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((Lower.Four.lower D hD).trans value_le_all)
  linarith [sq_nonneg D,pow_nonneg hD 3]

