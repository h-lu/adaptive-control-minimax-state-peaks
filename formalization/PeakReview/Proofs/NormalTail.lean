module

public import PeakReview.Proofs.Tensor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! An explicit normal tail bound for the slab estimate. -/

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

abbrev lineLaw := gaussianReal 0 1

theorem phi_eq (x : ℝ) : phi x = (√(2*π))⁻¹ * exp (-(x^2/2)) := by
  simp [phi,gaussianPDFReal,neg_div]

theorem phi_decay : Tendsto (fun x => -phi x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).atTop_div_const (by norm_num)
  simpa only [phi_eq,Function.comp_def,mul_zero,neg_zero] using
    ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (√(2*π))⁻¹).neg

theorem phi_deriv (x : ℝ) : HasDerivAt (fun y => -phi y) (x * phi x) x := by
  simp only [phi_eq]
  convert (((((hasDerivAt_id' x).pow 2).div_const 2).neg.exp).const_mul (√(2*π))⁻¹).neg using 1
  norm_num
  ring

theorem normal_tail {x : ℝ} (hx : 0 ≤ x) : x * lineLaw.real (Ioi x) ≤ phi x := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun y => -phi y) (y*phi y) y := fun y _ => phi_deriv y
  have hp : ∀ y ∈ Ioi x, 0 ≤ y * phi y :=
    fun y hy => mul_nonneg (hx.trans (le_of_lt hy)) (phi_pos y).le
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp phi_decay
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp phi_decay
  have hb := (integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi x)
  have hm : (∫ y in Ioi x, x * phi y) ≤ ∫ y in Ioi x, y * phi y :=
    setIntegral_mono_on (hb.const_mul _) hi measurableSet_Ioi
      (fun y hy => mul_le_mul_of_nonneg_right (le_of_lt hy) (phi_pos y).le)
  rw [integral_const_mul,he,sub_neg_eq_add,zero_add] at hm
  rw [Measure.real_def,lineLaw,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi (fun _ _ => (phi_pos _).le))]
  exact hm

theorem phi_two : phi 2 ≤ 1/18 := by
  have hs : (5/2:ℝ) ≤ √(2*π) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d2])
  have he : 27/10 ≤ exp 1 := by linarith [exp_one_gt_d9]
  rw [phi_eq,exp_neg,←mul_inv,inv_eq_one_div,one_div_le_one_div (by positivity) (by norm_num),
    show (2:ℝ)^2/2 = 1+1 by norm_num,exp_add]
  apply le_trans (show (18:ℝ) ≤ 5/2*(27/10*(27/10)) by norm_num)
  gcongr

theorem tail_multiple {x : ℝ} (h : 2 ≤ x) : x * phi x ≤ 2 * phi 2 := by
  have he : x ≤ 2 * exp (x^2/2 - 2^2/2) := by
    nlinarith [add_one_le_exp (x^2/2 - 2^2/2),sq_nonneg (x-2)]
  apply le_trans (mul_le_mul_of_nonneg_right he (phi_pos _).le)
  rw [phi_eq,phi_eq]
  exact le_of_eq (by
    rw [mul_mul_mul_comm,←exp_add,mul_assoc,
      show x^2/2-2^2/2+-(x^2/2) = -(2^2/2) by ring])

theorem tails {x : ℝ} (h : 2 ≤ x) :
    x^2 * lineLaw.real {z | |z| ≤ x}ᶜ ≤ 2/9 := by
  have hx : 0 ≤ x := by linarith
  have he : {z : ℝ | |z| ≤ x}ᶜ = Ioi x ∪ (fun z => -z) ⁻¹' Ioi x := by
    ext z
    simp [abs_le]
    grind
  have hn : lineLaw.map (fun z => -z) = lineLaw := by simp [lineLaw,gaussianReal_map_neg]
  have hn' : lineLaw.real ((fun z => -z) ⁻¹' Ioi x) = lineLaw.real (Ioi x) := by
    rw [Measure.real_def,←Measure.map_apply (measurable_neg) measurableSet_Ioi,hn]
    rfl
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (sq_nonneg _))
  rw [hn']
  linarith [tail_multiple h,mul_le_mul_of_nonneg_left (normal_tail hx) hx,phi_two]

theorem line_slab {d : ℝ} (hp : 0 < d) (hd : d ≤ 1) :
    exp (-(d^2)/17) ≤ lineLaw.real {x | |x| ≤ 2/d} := by
  have ht := tails ((le_div_iff₀ hp).mpr (by linarith) : 2 ≤ 2/d)
  rw [probReal_compl_eq_one_sub (measurableSet_le continuous_abs.measurable measurable_const),div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  rw [neg_div,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have hd2 : d^2 ≤ 1 := by nlinarith
  have hl := add_one_le_exp (d^2/17)
  have hn : 0 ≤ 1-d^2/18 := by linarith
  apply le_trans _ (mul_le_mul (show 1-d^2/18 ≤ _ by linarith) hl
    (by positivity) measureReal_nonneg)
  nlinarith [mul_le_mul_of_nonneg_left hd2 (sq_nonneg d)]

