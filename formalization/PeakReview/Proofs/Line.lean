module

public import PeakReview.Proofs.Quantile

/-! One-dimensional Prékopa–Leindler by matching quantiles and comparing derivatives. -/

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

variable {f g h : ℝ → ℝ} {a b s t : ℝ}

theorem transport_ineq {u v F G H : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t = 1)
    (hu : 0 < u) (hv : 0 < v) (hF : 0 < F) (hG : 0 < G) (hh : u^s*v^t ≤ H) :
    F^s * G^t ≤ H * (s*(F/u)+t*(G/v)) := by
  have h0 : 0 ≤ H := le_trans (by positivity) hh
  calc
    _ = (u^s*v^t)*((F/u)^s*(G/v)^t) := by
      rw [mul_mul_mul_comm (u^s),←mul_rpow hu.le (by positivity),
        ←mul_rpow hv.le (by positivity),mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hv.ne']
    _ ≤ _ := mul_le_mul hh
      (geom_mean_le_arith_mean2_weighted hs ht (by positivity) (by positivity) he)
      (by positivity) h0

theorem transport_interval (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) (hab : a < b)
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hc : ∀ x y, f x^s * g y^t ≤ h (s*x+t*y)) :
    (∫ z in a..b, f z)^s * (∫ z in a..b, g z)^t ≤ ∫ z in a..b, h z := by
  let F := ∫ z in a..b, f z
  let G := ∫ z in a..b, g z
  obtain ⟨pf,X,xa,xb,dx⟩ := quantile cf hf hab
  obtain ⟨pg,Y,ya,yb,dy⟩ := quantile cg hg hab
  let R := fun u => s*X u + t*Y u
  let H := fun y => ∫ z in a..y, h z
  let P := fun u => H (R u) - (F^s * G^t) * u
  have hd (u) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt P
      (h (R u) * (s*(F/f (X u)) + t*(G/g (Y u))) - F^s*G^t) u := by
    have hr : HasDerivAt R (s*(F/f (X u)) + t*(G/g (Y u))) u :=
      ((dx u hu).const_mul s).add ((dy u hu).const_mul t)
    have hl : HasDerivAt (fun z => (F^s*G^t)*z) (F^s*G^t) u := by
      simpa using (hasDerivAt_id' u).const_mul (F^s*G^t)
    exact ((primitive_deriv a ch (R u)).comp u hr).sub hl
  have hm : MonotoneOn P (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u hu =>
      (hd u hu).continuousAt.continuousWithinAt) (fun u hu =>
      (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    exact sub_nonneg.mpr (transport_ineq hs ht he (hf _) (hg _) pf pg (hc _ _))
  have h0 : R 0 = a := by simp only [R,xa,ya,←add_mul,he,one_mul]
  have h1 : R 1 = b := by simp only [R,xb,yb,←add_mul,he,one_mul]
  have hv := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [P,h0,h1,H,mul_one,mul_zero,sub_zero,intervalIntegral.integral_same,sub_nonneg,F,G] using hv

theorem transport_line (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (if' : Integrable f) (ig : Integrable g) (ih : Integrable h)
    (hc : ∀ x y, f x^s * g y^t ≤ h (s*x+t*y)) :
    (∫ z, f z)^s * (∫ z, g z)^t ≤ ∫ z, h z := by
  have lim (u : ℝ → ℝ) (hi : Integrable u) :
      Tendsto (fun b : ℝ => ∫ r in (-b)..b, u r) atTop (𝓝 (∫ r, u r)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  apply le_of_tendsto_of_tendsto
    (((lim f if').rpow_const (.inr hs)).mul ((lim g ig).rpow_const (.inr ht))) (lim h ih)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  exact transport_interval hs ht he (show -b < b by linarith) cf cg ch hf hg hc

