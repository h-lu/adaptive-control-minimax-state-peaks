module

public import PeakReview.Proofs.Marginal
public import PeakReview.Proofs.NormalTail

/-! Section probabilities, integration and conditioning on a symmetric coordinate interval. -/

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

variable {k : ℕ} {X : Type} [MeasurableSpace X] {F : Set (X × Euclid k)}

theorem section_meas (h : MeasurableSet F) : Measurable (sectionMass F) :=
  (measurable_measure_prodMk_left (ν := normalLaw k) h).ennreal_toReal

theorem section_int (μ : Measure X) [IsFiniteMeasure μ] (h : MeasurableSet F) :
    Integrable (sectionMass F) μ := by
  apply (integrable_const (1:ℝ)).mono' (section_meas h).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ sectionMass F x from measureReal_nonneg)]
    exact measureReal_le_one

theorem section_integral (μ : Measure X) (h : MeasurableSet F) :
    (μ.prod (normalLaw k)).real F = ∫ x, sectionMass F x ∂μ := by
  rw [Measure.real_def,Measure.prod_apply h,←integral_toReal
    (measurable_measure_prodMk_left h).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

theorem section_axis (μ : Measure X) (h : MeasurableSet F) {S : Set X} (hs : MeasurableSet S) :
    (μ.prod (normalLaw k)).real (F ∩ Prod.fst ⁻¹' S) = ∫ x in S, sectionMass F x ∂μ := by
  rw [section_integral _ (h.inter (measurable_fst hs)),← integral_indicator hs]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ S
  · simp [sectionMass,hx]
  simp [sectionMass,hx]

theorem map_real {E : Type} [MeasurableSpace E] {μ : Measure X} {ν : Measure E}
    {J : X → E} (hj : Measurable J) (he : μ.map J = ν)
    {S : Set E} (hs : MeasurableSet S) : ν.real S = μ.real (J ⁻¹' S) := by
  rw [←he,Measure.real_def,Measure.map_apply hj hs];rfl

theorem interval_covariance {f : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : Integrable f μ) (ha : ∀ x y : ℝ, |x| ≤ |y| → f y ≤ f x) {r : ℝ} (hr : 0 ≤ r) :
    let S := {x : ℝ | |x| ≤ r}
    μ.real S * (∫ x, f x ∂μ) ≤ ∫ x in S, f x ∂μ := by
  intro S
  have hs : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have h1 : (∫ _ in S, f r ∂μ) ≤ ∫ x in S, f x ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn hs
      (fun x hx => ha _ _ (by rw [abs_of_nonneg hr];exact hx))
  have h2 : (∫ x in Sᶜ, f x ∂μ) ≤ ∫ _ in Sᶜ, f r ∂μ := by
    apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hs.compl
    intro x hx
    exact ha _ _ (by rw [abs_of_nonneg hr];exact le_of_not_ge hx)
  rw [setIntegral_const,smul_eq_mul] at h1
  rw [setIntegral_const,smul_eq_mul,probReal_compl_eq_one_sub hs] at h2
  rw [←integral_add_compl hs hf]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ μ.real S from measureReal_nonneg),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (measureReal_le_one (μ := μ) (s := S)))]

theorem condition_slab {C : Set (ℝ × Euclid k)} (hc : IsClosed C) (hv : Convex ℝ C)
    (hs : ∀ v ∈ C, -v ∈ C) {d : ℝ} (hp : 0 < d) (hd : d ≤ 1) :
    exp (-(d^2)/17) * (lineLaw.prod (normalLaw k)).real C ≤
      (lineLaw.prod (normalLaw k)).real (C ∩ Prod.fst ⁻¹' {x : ℝ | |x| ≤ 2/d}) := by
  have hmono := ((marginal k C hc hv).2 hs).2
  apply le_trans (mul_le_mul_of_nonneg_right (line_slab hp hd) measureReal_nonneg)
  rw [section_integral _ hc.measurableSet,section_axis _ hc.measurableSet
    (measurableSet_le continuous_abs.measurable measurable_const)]
  exact interval_covariance (section_int _ hc.measurableSet) hmono (by positivity)

