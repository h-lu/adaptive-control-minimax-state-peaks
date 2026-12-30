module

public import PeakReview.Proofs.Moment
public import Mathlib.MeasureTheory.Integral.Average

/-! An inverse moment provides a section of positive mass and a large projected image. -/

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

open Module

variable {m k : ℕ}

theorem no_atom (hm : 0 < m) (x : Euclid m) : normalLaw m {x} = 0 := by
  have he : (WithLp.toLp 2 : Vec m → Euclid m) ⁻¹' {x} = {x.ofLp} := by
    ext y
    exact (WithLp.toLp_injective 2).eq_iff
  rw [normalLaw,←map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop)
    (measurableSet_singleton _),he,Measure.pi_singleton]
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hm⟩ : Fin m)) (measure_singleton _)

def proj (U : Submodule ℝ (Euclid m)) : Euclid m →ₗ[ℝ] Euclid (finrank ℝ U) :=
  (stdOrthonormalBasis ℝ U).repr.toLinearEquiv.toLinearMap.comp U.orthogonalProjectionOnto.toLinearMap

theorem proj_norm (U : Submodule ℝ (Euclid m)) (x : Euclid m) :
    ‖proj U x‖ = ‖U.starProjection x‖ := by
  rw [Submodule.starProjection_apply]
  exact (stdOrthonormalBasis ℝ U).repr.norm_map _

theorem proj_law (U : Submodule ℝ (Euclid m)) :
    (normalLaw m).map (proj U) = normalLaw (finrank ℝ U) := by
  apply map_standard
  let e := (stdOrthonormalBasis ℝ U).repr
  intro t
  refine ⟨(e.symm t : U),e.symm.norm_map t,?_⟩
  intro x
  change ⟪e (U.orthogonalProjectionOnto x),t⟫ = ⟪x,(e.symm t : U).val⟫
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← e.inner_map_map (U.orthogonalProjectionOnto x) (e.symm t),e.apply_symm_apply]

theorem positive_choice {μ : Measure (Euclid m)} [IsProbabilityMeasure μ]
    {f : Euclid m → ℝ} (hi : Integrable f μ) {V : ℝ} (hv : 0 < V) (he : ∫ q, f q ∂μ = V)
    (P : Euclid m →ₗ[ℝ] Euclid n) (hP : μ.map P = normalLaw n) (b : Euclid m)
    (j : ℕ) (hj : 2*(j+2) ≤ n) :
    ∃ q, 0 < f q ∧ V*((n:ℝ)/exp 1)^(j+1) ≤ f q * ‖P (q+b)‖^(2*(j+1)) := by
  let A := V*((n:ℝ)/exp 1)^(j+1)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 < A := by unfold A;positivity
  have hm := P.continuous_of_finiteDimensional.measurable
  let w := invPower (P b) (2*(j+1))
  obtain ⟨hw,hb⟩ := moment (P b) j hj
  rw [←hP] at hw hb
  have hw' : Integrable (w ∘ P) μ := hw.comp_measurable hm
  have hnul : μ (P ⁻¹' {-P b}) = 0 := by
    rw [←Measure.map_apply hm (measurableSet_singleton _),hP]
    exact no_atom (by omega) _
  obtain ⟨q,hq,hle⟩ := exists_notMem_null_le_integral
    ((hw'.const_mul A).sub hi) hnul
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hw'.const_mul A) hi,integral_const_mul,he] at hle
  rw [integral_map hm.aemeasurable hw.1] at hb
  have htop : A*(exp 1/(n:ℝ))^(j+1) = V := by
    unfold A
    rw [mul_assoc,←mul_pow,div_mul_div_cancel₀ (exp_pos _).ne',div_self hn.ne',one_pow,mul_one]
  have hq' : P (q+b) ≠ 0 := by
    rw [map_add,Ne,add_eq_zero_iff_eq_neg]
    exact hq
  have hpt : 0 < ‖P (q+b)‖^(2*(j+1)) := pow_pos (norm_pos_iff.mpr hq') _
  have hlow : A * (‖P (q+b)‖^(2*(j+1)))⁻¹ ≤ f q := by
    have hu := hle.trans (sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_left hb hA.le).trans_eq htop))
    rw [map_add]
    exact sub_nonpos.mp hu
  exact ⟨q,(mul_pos hA (inv_pos.mpr hpt)).trans_le hlow,
    (div_le_iff₀ hpt).mp (by rwa [div_eq_mul_inv])⟩

theorem slice_pow {l V f x : ℝ} (hf : 0 < f) (hv : 0 < V) (hx : 0 ≤ x) (hl : 0 ≤ l)
    {p j : ℕ} (hp : 0 < p) (he : p = 2*j) (hu : V * (l/exp 1)^j ≤ f*x^p) :
    √(l/exp 1) * (V/f)^(1/(p:ℝ)) ≤ x := by
  apply (pow_le_pow_iff_left₀ (by positivity) hx hp.ne').mp
  rw [mul_pow,one_div,rpow_inv_natCast_pow (by positivity) hp.ne',he,pow_mul,sq_sqrt (by positivity)]
  rw [←mul_div_assoc,div_le_iff₀ hf,mul_comm,mul_comm _ f]
  rwa [he] at hu

end Gauss

theorem slice : Claim.slice := by
  intro m k F hc V hv U b p l hp hpe hl
  obtain ⟨j,hj⟩ := hpe.two_dvd
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have he : p = 2*(r+1) := by omega
  have hi := Gauss.section_int (normalLaw m) hc.measurableSet
  have hv' : ∫ q, sectionMass F q ∂normalLaw m = V :=
    (Gauss.section_integral _ hc.measurableSet).symm
  obtain ⟨q,hq,hb⟩ := Gauss.positive_choice hi hv hv' (Gauss.proj U)
    (Gauss.proj_law U) b r (by change 2*(r+2) ≤ l;omega)
  rw [Gauss.proj_norm,←he] at hb
  exact ⟨q,hq,Gauss.slice_pow hq hv (norm_nonneg _) (Nat.cast_nonneg _) hp he hb⟩

