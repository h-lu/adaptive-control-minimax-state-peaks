module

public import PeakReview.Proofs.Laplace

/-! The beta integral and the factorial constant in the shifted negative moment. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory
open scoped RealInnerProductSpace
namespace Gauss

variable {c : ℝ}

def betaKernel (k : ℕ) (c u : ℝ) := u^k / (1+c*u)^(k+2)

theorem beta_integral (k : ℕ) (hc : 0 < c) :
    IntegrableOn (betaKernel k c) (Ioi 0) ∧
    (∫ u in Ioi 0, betaKernel k c u) = c⁻¹^(k+1) / (k+1:ℝ) := by
  let G := fun x : ℝ => (x/(1+c*x))^(k+1) / (k+1:ℝ)
  have hg (u : ℝ) (hu : u ∈ Ici 0) : HasDerivAt G (betaKernel k c u) u := by
    have h1 : 0 < 1+c*u := by have := (show 0 ≤ u from hu);positivity
    have hm : HasDerivAt (fun x => 1+c*x) c u := by
      simpa using ((hasDerivAt_id' u).const_mul c).const_add 1
    have he : HasDerivAt (fun x => x/(1+c*x)) (1/(1+c*u)^2) u := by
      convert (hasDerivAt_id' u).div hm h1.ne' using 1
      ring
    unfold G
    convert (he.pow (k+1)).div_const (k+1:ℝ) using 1
    simp only [betaKernel,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,div_pow,pow_add]
    field_simp
  have hp : ∀ u ∈ Ioi (0:ℝ), 0 ≤ betaKernel k c u := by
    intro u hu
    have : 0 < u := hu
    unfold betaKernel
    positivity
  have hl : Tendsto (fun x : ℝ => x / (1+c*x)) atTop (𝓝 c⁻¹) := by
    have ht : Tendsto (fun x : ℝ => (x⁻¹+c)⁻¹) atTop (𝓝 c⁻¹) := by
      simpa using (tendsto_inv_atTop_zero.add_const c).inv₀ (by linarith)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp
  have ht : Tendsto G atTop (𝓝 (c⁻¹^(k+1) / (k+1:ℝ))) :=
    (hl.pow _).div_const _
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hg hp ht,by
    simpa [G] using integral_Ioi_of_hasDerivAt_of_nonneg' hg hp ht⟩

theorem factorial_bound (j : ℕ) : ((j:ℝ)+1)^j ≤ (j.factorial : ℝ) * (exp 1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (1 + ((j:ℝ)+1)⁻¹)^(j+1) ≤ exp 1 := by
      apply le_trans (pow_le_pow_left₀ (by positivity) (show 1+((j:ℝ)+1)⁻¹ ≤ exp ((j:ℝ)+1)⁻¹ by
        rw [add_comm];exact Real.add_one_le_exp _) (j+1))
      rw [←Real.exp_nat_mul,Nat.cast_succ,mul_inv_cancel₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (j+1))
    rw [←mul_pow,mul_add,mul_one,mul_inv_cancel₀ (by positivity),pow_succ ((j:ℝ)+1)] at hm
    rw [Nat.cast_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (exp 1)]
    exact hm.trans (by
      convert mul_le_mul_of_nonneg_right ih
        (by positivity : 0 ≤ ((j:ℝ)+1)*exp 1) using 1 <;> ring)

theorem moment_factor (k : ℕ) {l : ℝ} (hl : 0 < l) :
    (l/(↑(k+2:ℕ):ℝ))⁻¹^(k+1) / (k+1:ℝ) ≤
      (k.factorial : ℝ) * (exp 1 / l)^(k+1) := by
  have he := factorial_bound (k+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at he
  rw [inv_div,div_pow,div_pow]
  field_simp
  push_cast
  convert he using 1; ring

