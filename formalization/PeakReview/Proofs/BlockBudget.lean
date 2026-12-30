module

public import PeakReview.Proofs.GroupMove
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Charging each halving step against a linear loss in the exponent. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

open MeasureTheory Set Real ProbabilityTheory Module
open scoped RealInnerProductSpace
namespace Completion

variable {m k r : ℕ}

def gain (m : ℕ) (δ : ℝ) := exp (-3*(m:ℝ)) * (m*δ)^m

theorem gain_nn (m : ℕ) {δ : ℝ} (h : 0 ≤ δ) : 0 ≤ gain m δ := by
  unfold gain; positivity

theorem small_gain (hm : m < 16) {δ : ℝ} (h : 0 ≤ δ) : gain m δ ≤ δ^m := by
  have he : (m:ℝ) ≤ exp 3 := by
    have hb : (m:ℝ) ≤ 15 := by exact_mod_cast (show m ≤ 15 by omega)
    have h1 : (2.7:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    rw [show (3:ℝ) = ↑(3:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
    exact hb.trans ((by norm_num : (15:ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h1 _))
  rw [gain,mul_comm (-3:ℝ),exp_nat_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [←mul_assoc,exp_neg,←div_eq_inv_mul]
  exact mul_le_of_le_one_left h ((div_le_one (exp_pos _)).mpr he)

theorem entropy_part {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y ≤ x*log x + x*log 2 + (y/2-x) := by
  have hb := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < y/(2*x) by positivity)) hx.le
  rw [log_div hy.ne' (by positivity),log_mul (by norm_num) hx.ne',
    show x * (y/(2*x)-1) = y/2-x by field_simp] at hb
  linarith

theorem loss_bound {x y p : ℝ} (hk : 8 ≤ y) (hh : y ≤ x) (hu : x ≤ y+1)
    (hp : y-3 ≤ p) :
    (x+y)^2/(17*p) ≤ 0.4*x := by
  rw [div_le_iff₀ (by linarith)]
  have h1 : (x-y)^2 ≤ 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ x)
  nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hk)]

theorem log_gain {x y p : ℝ} (hk : 8 ≤ y) (hh : y ≤ x) (hu : x ≤ y+1)
    (hp : y-3 ≤ p) :
    -3*(x+y) + (x+y)*log (x+y) ≤
    (-3*y + y*log y) + x * (log x - log 2 - 1/2) + -((x+y)^2)/(17*p) := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have he : log 2 ≤ 0.7 := by linarith [log_two_lt_d9]
  rw [neg_div]
  linarith [entropy_part hx (add_pos hx hy),entropy_part hy (add_pos hx hy),
    loss_bound hk hh hu hp,mul_le_mul_of_nonneg_left he hx.le,mul_le_mul_of_nonneg_left he hy.le]

theorem large_gain {p h : ℕ} (hm : m = h+k) (hk : 8 ≤ k) (hh : k ≤ h)
    (hu : h ≤ k+1) (hp : k ≤ p+3) {δ : ℝ} (hd : 0 < δ) :
    gain m δ ≤ gain k δ * rate (h*δ/2)^h * exp (-((m:ℝ)^2)/(17*p)) := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (k:ℝ) ≤ h := by exact_mod_cast hh
  have hu' : (h:ℝ) ≤ k+1 := by exact_mod_cast hu
  have hp' : (k:ℝ) ≤ p+3 := by exact_mod_cast hp
  have hk0 : (0:ℝ) < k := by linarith
  have hh0 : (0:ℝ) < h := by linarith
  rw [hm,gain,gain,rate,Nat.cast_add]
  rw [←Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),log_exp,log_pow,
    log_mul (add_pos hh0 hk0).ne' hd.ne',
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow,log_div (by positivity) (by positivity),log_sqrt (exp_pos 1).le,log_exp,
    log_div (by positivity) (by positivity),log_mul hh0.ne' hd.ne',
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_mul hk0.ne' hd.ne',Nat.cast_add]
  linarith [log_gain hk' hh' hu' (sub_le_iff_le_add.mpr hp')]

