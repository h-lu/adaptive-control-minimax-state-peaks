module

public import PeakReview.Proofs.NormalTail
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A shift-uniform Gaussian transform bound by completing the square. -/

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

variable {u : ℝ}

theorem laplace_one (hu : 0 ≤ u) (b : ℝ) :
    (∫ x : ℝ, exp (-((x+b)^2*u)) ∂lineLaw) ≤ (√(1+2*u))⁻¹ := by
  let c := 1+2*u
  have hp : 0 < c := by unfold c; positivity
  let v := 2*u*b/c
  have eq (x : ℝ) :
      phi x * exp (-((x+b)^2*u)) =
      ((√(2*π))⁻¹ * exp (-(b^2*u/c))) * exp (-(c/2)*(x+v)^2) := by
    rw [phi_eq, mul_assoc,←exp_add,mul_assoc,←exp_add]
    congr 2
    unfold v c
    field_simp
    ring
  unfold lineLaw
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul,show gaussianPDFReal 0 1 = phi from rfl,eq]
  rw [integral_const_mul,integral_add_right_eq_self (fun x : ℝ => exp (-(c/2)*x^2)) v,
    integral_gaussian]
  have he : exp (-(b^2*u/c)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) he) (sqrt_nonneg _))
  rw [show π/(c/2) = 2*π/c by ring,Real.sqrt_div (by positivity),←div_eq_inv_mul]
  exact le_of_eq (by change √(2*π)/√c/√(2*π) = (√c)⁻¹;field_simp)

theorem laplace (hu : 0 ≤ u) (b : Euclid n) :
    (∫ x, exp (-(‖x+b‖^2*u)) ∂normalLaw n) ≤ (√(1+2*u))⁻¹^n := by
  rw [normalLaw,←map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  let f := fun (i : Fin n) (x : ℝ) => exp (-((x+b i)^2*u))
  have he (x : Vec n) : exp (-(‖WithLp.toLp 2 x + b‖^2*u)) = ∏ i, f i (x i) := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_mul,←Finset.sum_neg_distrib,exp_sum]
    rfl
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ) f]
  calc
    _ ≤ ∏ _i : Fin n, (√(1+2*u))⁻¹ := Finset.prod_le_prod₀
      (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) (fun i _ => laplace_one hu (b i))
    _ = _ := by simp

theorem laplace_dim (hu : 0 ≤ u) (j : ℕ) (hj : 0 < j) (hl : 2*j ≤ n) :
    (√(1+2*u))⁻¹^n ≤ 1 / (1 + (n:ℝ)/j * u)^j := by
  have hpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have hr : 2*(j:ℝ) ≤ n := by exact_mod_cast hl
  let y := (n:ℝ)/(2*j)
  have hy : 1 ≤ y := (one_le_div (by positivity)).mpr hr
  rw [inv_pow,one_div]
  apply inv_anti₀ (by positivity)
  have he := one_add_mul_self_le_rpow_one_add (show -1 ≤ 2*u by linarith) hy
  rw [show y*(2*u) = (n:ℝ)/j*u by unfold y;ring] at he
  apply le_trans (pow_le_pow_left₀ (by positivity) he j)
  rw [←rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow,←rpow_mul_natCast (by positivity)]
  exact le_of_eq (congrArg (fun x : ℝ => (1+2*u)^x) (by unfold y;field_simp))

