module

public import PeakReview.Proofs.Tensor

/-! Prékopa’s Gaussian marginal inequality for closed convex sections, including zero masses. -/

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

open Metric

variable {k : ℕ} {C : Set (ℝ × Euclid k)}

theorem dist_convex (hc : IsClosed C) (hne : C.Nonempty) (hv : Convex ℝ C)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1) (x y : ℝ × Euclid k) :
    infDist (s • x + t • y) C ≤ s * infDist x C + t * infDist y C := by
  obtain ⟨a,ha,hx⟩ := hc.exists_infDist_eq_dist hne x
  obtain ⟨b,hb,hy⟩ := hc.exists_infDist_eq_dist hne y
  apply (infDist_le_dist_of_mem (hv ha hb hs ht he)).trans
  rw [hx,hy,dist_eq_norm_sub,dist_eq_norm_sub,dist_eq_norm_sub,
    add_sub_add_comm,←smul_sub,←smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]

def soften (C : Set (ℝ × Euclid k)) (n : ℕ) (x : ℝ) (z : Euclid k) :=
  exp (-(n * infDist (x,z) C))

theorem soft_test (C : Set (ℝ × Euclid k)) (n : ℕ) (x : ℝ) : Test (soften C n x) := by
  refine ⟨?_,fun _ => exp_pos _,fun z => exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))⟩
  exact (continuous_const.mul ((continuous_infDist_pt C).comp
    (continuous_const.prodMk continuous_id))).neg.rexp

theorem soft_lim (hc : IsClosed C) (hne : C.Nonempty) (x : ℝ) :
    Tendsto (fun n => ∫ z, soften C n x z ∂normalLaw k) atTop (𝓝 (sectionMass C x)) := by
  have hm : MeasurableSet {z | (x,z) ∈ C} := hc.measurableSet.preimage (by fun_prop)
  rw [sectionMass,←integral_indicator_one hm]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (soft_test C n x).cont.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (soft_test C n x).norm_le)
  apply ae_of_all
  intro z
  by_cases hz : (x,z) ∈ C
  · simp [soften,hz,infDist_zero_of_mem hz]
  have hpos := (hc.notMem_iff_infDist_pos hne).mp hz
  rw [indicator_of_notMem (show z ∉ {z | (x,z) ∈ C} from hz)]
  exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)

theorem marginal_log (hc : IsClosed C) (hv : Convex ℝ C)
    (x y t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    sectionMass C x ^ (1-t) * sectionMass C y ^ t ≤ sectionMass C ((1-t)*x+t*y) := by
  have hs := sub_pos.mpr ht'
  rcases C.eq_empty_or_nonempty with h|h
  · simp [h,sectionMass,Real.zero_rpow ht.ne',Real.zero_rpow hs.ne']
  apply le_of_tendsto_of_tendsto' (((soft_lim hc h x).rpow_const (.inr hs.le)).mul
    ((soft_lim hc h y).rpow_const (.inr ht.le))) (soft_lim hc h _)
  intro n
  apply tensor hs.le ht.le (sub_add_cancel 1 t) (soft_test _ _ _) (soft_test _ _ _) (soft_test _ _ _)
  intro z w
  unfold soften
  rw [←exp_mul,←exp_mul,←exp_add,exp_le_exp]
  have hu := mul_le_mul_of_nonneg_left
    (dist_convex hc h hv hs.le ht.le (sub_add_cancel 1 t) (x,z) (y,w)) (Nat.cast_nonneg n)
  change (n:ℝ) * infDist ((1-t)*x+t*y,(1-t) • z + t • w) C ≤
    n * ((1-t)*infDist (x,z) C + t*infDist (y,w) C) at hu
  linarith

theorem marginal_even (hc : IsClosed C) (h : ∀ v ∈ C, -v ∈ C) (x : ℝ) :
    sectionMass C (-x) = sectionMass C x := by
  let N : Euclid k ≃ₗᵢ[ℝ] Euclid k := LinearIsometryEquiv.neg ℝ
  have he : (normalLaw k).map N = normalLaw k := stdGaussian_map N
  have hm : MeasurableSet {z | (-x,z) ∈ C} := hc.measurableSet.preimage (by fun_prop)
  unfold sectionMass Measure.real
  rw [←he,Measure.map_apply N.continuous.measurable hm,he]
  congr 2
  ext z
  change (-x,-z) ∈ C ↔ (x,z) ∈ C
  exact ⟨fun hz => by simpa using h (-x,-z) hz,fun hz => h (x,z) hz⟩

theorem symm_mono {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x)
    (hl : ∀ x y t : ℝ, 0 < t → t < 1 → f x^(1-t)*f y^t ≤ f ((1-t)*x+t*y))
    (x y : ℝ) (h : |x| ≤ |y|) : f y ≤ f x := by
  have hne (x) : f |x| = f x := by cases le_total x 0 with
    | inl h => rw [abs_of_nonpos h,he]
    | inr h => rw [abs_of_nonneg h]
  rw [←hne x,←hne y]
  rcases h.eq_or_lt with hh|hh
  · rw [hh]
  have hy := (abs_nonneg x).trans_lt hh
  let t := (|y|-|x|)/(2*|y|)
  have hp : 0 < t := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : t < 1 := (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg x])
  have hm := hl |y| (-|y|) t hp ht
  rw [he,← Real.rpow_add_of_nonneg (hf _) (by linarith) hp.le,sub_add_cancel,rpow_one] at hm
  rwa [show (1-t)*|y|+t*(-|y|) = |x| by unfold t; field_simp;ring] at hm

end Gauss

theorem marginal : Claim.marginal := by
  intro k C hc hv f
  have hm := Gauss.marginal_log hc hv
  exact ⟨hm,fun h => ⟨Gauss.marginal_even hc h,Gauss.symm_mono (fun _ => measureReal_nonneg)
    (Gauss.marginal_even hc h) hm⟩⟩

