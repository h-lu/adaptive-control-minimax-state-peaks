module

public import PeakReview.Proofs.MomentFactor
public import PeakReview.Proofs.Slices

/-! Fubini and the inverse-power moment for a translated standard Gaussian. -/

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

def kernel (k : ℕ) (b : Euclid n) (p : ℝ × Euclid n) :=
  p.1^k * exp (-(‖p.2+b‖^2*p.1))

theorem kernel_bound (k : ℕ) (hl : 2*(k+2) ≤ n) (b : Euclid n) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, kernel k b (u,x) ∂normalLaw n) ≤ betaKernel k ((n:ℝ)/↑(k+2:ℕ)) u := by
  unfold kernel betaKernel
  dsimp only
  rw [integral_const_mul,div_eq_mul_one_div (u^k)]
  exact mul_le_mul_of_nonneg_left ((laplace hu b).trans
    (laplace_dim hu _ (by omega) hl)) (pow_nonneg hu _)

theorem kernel_int (k : ℕ) (hl : 2*(k+2) ≤ n) (b : Euclid n) :
    Integrable (kernel k b) ((volume.restrict (Ioi 0)).prod (normalLaw n)) := by
  have hm : AEStronglyMeasurable (kernel k b)
      ((volume.restrict (Ioi 0)).prod (normalLaw n)) := by unfold kernel;fun_prop
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 < u := hu
    refine (integrable_const (u^k)).mono' (by unfold kernel;fun_prop) (ae_of_all _ ?_)
    intro x
    change ‖u^k * exp (-(‖x+b‖^2*u))‖ ≤ u^k
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      have ht := mul_nonneg (sq_nonneg ‖x+b‖) hp.le;linarith))
  · have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (beta_integral k (by positivity : 0 < (n:ℝ)/↑(k+2:ℕ))).1.mono'
      hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 < u := hu
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have he (x) : ‖kernel k b (u,x)‖ = kernel k b (u,x) := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold kernel;dsimp;positivity)]
    simp_rw [he]
    exact kernel_bound k hl b hp.le

theorem kernel_gamma (k : ℕ) (b x : Euclid n) (h : 0 < ‖x+b‖) :
    (∫ u in Ioi 0, kernel k b (u,x)) = k.factorial * (‖x+b‖^(2*(k+1)))⁻¹ := by
  have ht := integral_rpow_mul_exp_neg_mul_Ioi
    (show (0:ℝ) < (k:ℝ)+1 by positivity) (sq_pos_of_pos h)
  rw [Gamma_nat_eq_factorial,add_sub_cancel_right] at ht
  simp only [rpow_natCast,←Nat.cast_succ,one_div,inv_pow] at ht
  rw [mul_comm,pow_mul]
  exact ht

def invPower (b : Euclid n) (p : ℕ) (x : Euclid n) := (‖x+b‖^p)⁻¹

theorem moment (b : Euclid n) (k : ℕ) (hl : 2*(k+2) ≤ n) :
    Integrable (invPower b (2*(k+1))) (normalLaw n) ∧
    (∫ x, invPower b (2*(k+1)) x ∂normalLaw n) ≤ (exp 1 / (n:ℝ))^(k+1) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  let F := invPower b (2*(k+1))
  let G := fun x => ∫ u in Ioi 0, kernel k b (u,x)
  have hK := kernel_int k hl b
  have hi : Integrable G (normalLaw n) := hK.integral_prod_right
  have hlo (x) : (k.factorial:ℝ) * F x ≤ G x := by
    rcases (norm_nonneg (x+b)).eq_or_lt with hz|hz
    · have he : F x = 0 := by simp [F,invPower,←hz]
      rw [he,mul_zero]
      exact setIntegral_nonneg measurableSet_Ioi (fun u hu =>
        mul_nonneg (pow_nonneg (le_of_lt hu) _) (exp_pos _).le)
    exact (kernel_gamma k b x hz).ge
  have hF : Integrable (fun x => (k.factorial:ℝ) * F x) (normalLaw n) := by
    apply hi.mono' (by unfold F invPower;fun_prop)
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F invPower;positivity)]
      exact hlo x
  constructor
  · simpa only [inv_mul_cancel_left₀ hf.ne'] using hF.const_mul (k.factorial:ℝ)⁻¹
  apply le_of_mul_le_mul_left _ hf
  rw [←integral_const_mul]
  apply (integral_mono hF hi hlo).trans
  unfold G
  rw [← integral_prod_symm _ hK,integral_prod _ hK]
  obtain ⟨hβ,eβ⟩ := beta_integral k (by positivity : 0 < (n:ℝ)/↑(k+2:ℕ))
  apply le_trans _ (eβ.le.trans (moment_factor k hn))
  exact setIntegral_mono_on hK.integral_prod_left hβ measurableSet_Ioi
    (fun _ hu => kernel_bound k hl b (le_of_lt hu))

