module

public import PeakReview.Proofs.Common
public import PeakReview.Proofs.Three

/-! Matching constants and the quadratic remainder in dimension three. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem three_lb (D : ℝ) (hD : 0 ≤ D) : ENNReal.ofReal (8*D^3) ≤ gamma 3 D := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((Lower.Three.lower D hD).1.trans value_le_all)
  have he : 0 ≤ lowerExtra D := by unfold lowerExtra;split <;> norm_num
  linarith [mul_nonneg he (sq_nonneg D)]

theorem common_three : common 3 8 := by
  obtain ⟨c,hc,_,_,hu⟩ := fixed_leading 3 (by decide)
  have hl := common_lb hc three_lb
  norm_num [H_four] at hu
  rwa [show (8:ℝ) = c by linarith]

theorem threeRate : Claim.threeRate := by
  obtain ⟨C,hC,h⟩ := leadingPolicy 3 (by decide)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with D hh hD
  have hf := gamma_finite (by decide : 1 ≤ 3) hD
  have hl := (ENNReal.ofReal_le_iff_le_toReal hf).mp (three_lb D hD)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  norm_num [H_four] at hh
  have hu : (gamma 3 D).toReal ≤ 8*D^3+C*D^2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((allValue_le_cost _).trans hh)
  exact ⟨hf,by linarith⟩

