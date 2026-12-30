module

public import PeakReview.Proofs.Slices
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A Householder reflection isolates the coordinate of a slab. -/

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

open scoped InnerProductSpace

theorem axis (v : Euclid (n+1)) :
    ∃ J : ℝ × Euclid n →ₗ[ℝ] Euclid (n+1),
      (lineLaw.prod (normalLaw n)).map J = normalLaw (n+1) ∧
      ∀ p, ⟪v,J p⟫ = ‖v‖ * p.1 := by
  let e : Euclid (n+1) := (EuclideanSpace.basisFun _ ℝ) 0
  let u := ‖v‖ • e
  have hu : ‖u‖ = ‖v‖ := by
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun _ ℝ).norm_eq_one _
    simp [u,norm_smul,he]
  let T := (ℝ ∙ (u-v))ᗮ.reflection
  have ht : T u = v := Submodule.reflection_sub hu
  refine ⟨T.toLinearEquiv.toLinearMap.comp (cons n),?_,?_⟩
  · change Measure.map (T ∘ cons n) _ = _
    rw [← Measure.map_map T.continuous.measurable (cons n).continuous_of_finiteDimensional.measurable,
      cons_law]
    exact stdGaussian_map T
  intro p
  change ⟪v,T (cons n p)⟫ = ‖v‖ * p.1
  conv => lhs;lhs;rw [←ht]
  rw [T.inner_map_map,real_inner_smul_left]
  simp [e,EuclideanSpace.inner_single_left,cons]

theorem slab_add {C : Set (Euclid n)} (hc : IsClosed C) (hv : Convex ℝ C)
    (hs : ∀ v ∈ C, -v ∈ C) (v : Euclid n) (hd : ‖v‖ ≤ 1) :
    exp (-(‖v‖^2)/17) * (normalLaw n).real C ≤
      (normalLaw n).real (C ∩ {x | |⟪v,x⟫| ≤ 2}) := by
  by_cases hz : v = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  cases n with
  | zero => exact (hz (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨J,hJ,he⟩ := axis v
    have hcont := J.continuous_of_finiteDimensional
    have hm : IsClosed {x | |⟪v,x⟫| ≤ 2} := isClosed_le (by fun_prop) continuous_const
    rw [map_real hcont.measurable hJ hc.measurableSet,
      map_real hcont.measurable hJ (hc.inter hm).measurableSet]
    have hu : J ⁻¹' {x | |⟪v,x⟫| ≤ 2} = Prod.fst ⁻¹' {x : ℝ | |x| ≤ 2/‖v‖} := by
      ext p
      change |⟪v,J p⟫| ≤ 2 ↔ |p.1| ≤ 2/‖v‖
      rw [he,abs_mul,abs_of_pos hp,le_div_iff₀ hp,mul_comm]
    rw [preimage_inter,hu]
    apply condition_slab (hc.preimage hcont) (hv.linear_preimage J) _ hp hd
    intro p hp
    change J (-p) ∈ C
    rw [map_neg]
    exact hs _ hp

variable {N : ℕ}

def axisVector (U : Euclid n →ₗᵢ[ℝ] Euclid N) (i : Fin N) : Euclid n :=
  WithLp.toLp 2 (fun j => U ((EuclideanSpace.basisFun _ ℝ) j) i)

theorem axis_eval (U : Euclid n →ₗᵢ[ℝ] Euclid N) (i : Fin N) (x : Euclid n) :
    ⟪axisVector U i,x⟫ = U x i := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he : x = ∑ j, x j • e j := by
    simpa [e] using (e.sum_repr x).symm
  conv => rhs;rw [he,map_sum]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,axisVector,e]

theorem axis_norm (U : Euclid n →ₗᵢ[ℝ] Euclid N) (i : Fin N) : ‖axisVector U i‖ ≤ 1 := by
  let v := axisVector U i
  have ht : ‖U v i‖ ≤ ‖v‖ := (PiLp.norm_apply_le (U v) i).trans_eq (U.norm_map v)
  rw [←axis_eval,show axisVector U i = v from rfl,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  change ‖v‖ ≤ 1
  nlinarith [sq_nonneg (‖v‖-1)]

theorem axis_sum (U : Euclid n →ₗᵢ[ℝ] Euclid N) :
    ∑ i, ‖axisVector U i‖^2 = n := by
  simp only [EuclideanSpace.real_norm_sq_eq,axisVector]
  rw [Finset.sum_comm]
  simp_rw [←EuclideanSpace.real_norm_sq_eq,U.norm_map,OrthonormalBasis.norm_eq_one]
  simp


theorem slabs (v : Fin N → Euclid n) (h : ∀ i, ‖v i‖ ≤ 1) (s : Finset (Fin N)) :
    exp (-(∑ i ∈ s, ‖v i‖^2)/17) ≤
      (normalLaw n).real {x | ∀ i ∈ s, |⟪v i,x⟫| ≤ 2} := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let C := {x | ∀ j ∈ s, |⟪v j,x⟫| ≤ 2}
    have hc : IsClosed C := by
      simp only [C,ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    have hv : Convex ℝ C := by
      intro x hx y hy a b ha hb he j hj
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx j hj) ha)
        (mul_le_mul_of_nonneg_left (hy j hj) hb)).trans_eq (by rw [←add_mul,he,one_mul])
    have hs : ∀ x ∈ C, -x ∈ C := fun x hx j hj => by simpa using hx j hj
    have he : {x | ∀ j ∈ insert i s, |⟪v j,x⟫| ≤ 2} = C ∩ {x | |⟪v i,x⟫| ≤ 2} := by
      ext; simp [C,and_comm]
    rw [he,Finset.sum_insert hi,neg_add,add_div,exp_add]
    exact (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (slab_add hc hv hs _ (h i))

end Gauss

theorem slabMass : Claim.slabMass := by
  intro m N U
  have h := Gauss.slabs _ (Gauss.axis_norm U) Finset.univ
  simpa only [Gauss.axis_eval,Gauss.axis_sum,Finset.mem_univ,forall_true_left] using h

