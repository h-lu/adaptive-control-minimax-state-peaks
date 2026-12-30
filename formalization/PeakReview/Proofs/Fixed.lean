module

public import PeakReview.Proofs.Grow
public import PeakReview.Proofs.Polynomial

/-! Theorem 1.3, inequality (1.8) and its two fixed-dimensional order consequences. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ}

theorem fixedBounds : Claim.fixedBounds := by
  intro n hn D hD
  have hn' : 1 ≤ n := by omega
  refine ⟨?_,value_le_all,allValue_le_cost _,poly_peak hn' hD (.inl rfl),poly_peak hn' hD (.inr rfl)⟩
  apply le_iInf
  intro K
  obtain ⟨A,w,ha,hw,h⟩ := cofactors n hn D hD K
  exact (ENNReal.ofReal_le_ofReal h).trans (state_le_cost ha hw le_rfl)

def polyCoeff (n k : ℕ) := (n.choose k : ℝ) * H (k+1) * H k

theorem polyCoeff_nonneg (n k : ℕ) : 0 ≤ polyCoeff n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (H_nonneg _)) (H_nonneg _)

theorem poly_as_sum (n : ℕ) (D : ℝ) :
    poly n D = ∑ k ∈ Finset.range (n+1), polyCoeff n k * D^k := rfl

theorem poly_ge (n : ℕ) (hD : 0 ≤ D) : 1 ≤ poly n D := by
  rw [poly_as_sum]
  have h := Finset.single_le_sum (f := fun k => polyCoeff n k * D^k)
    (fun i _ => mul_nonneg (polyCoeff_nonneg _ _) (pow_nonneg hD _))
    (Finset.mem_range.mpr (Nat.succ_pos n))
  simpa [polyCoeff] using h

theorem poly_order (n : ℕ) (hD : 1 ≤ D) : poly n D ≤ poly n 1 * D^n := by
  rw [poly_as_sum,poly_as_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [one_pow,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (polyCoeff_nonneg _ _)

theorem power_lower (hn : 2 ≤ n) (hD : 0 ≤ D) :
    ENNReal.ofReal (n * D^n) ≤ V n (n+1) D := by
  apply le_trans _ (fixedBounds n hn D hD).1
  apply ENNReal.ofReal_le_ofReal
  have he : 0 ≤ lowerExtra D := by unfold lowerExtra; split <;> norm_num
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (mul_nonneg he (pow_nonneg hD _)))

theorem fixedOrder : Claim.fixedOrder := by
  intro n hn
  have hn' : 1 ≤ n := by omega
  refine ⟨n,poly n 1,by exact_mod_cast hn',zero_lt_one.trans_le (poly_ge _ zero_le_one),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  have hd := zero_le_one.trans hD
  exact ⟨(power_lower hn hd).trans value_le_all,allValue_le_cost _,
    (poly_peak hn' hd (.inl rfl)).trans (ENNReal.ofReal_le_ofReal (poly_order _ hD))⟩

