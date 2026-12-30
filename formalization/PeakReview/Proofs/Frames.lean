module

public import PeakReview.Proofs.Operators

/-! Dropping a prescribed direction from an orthonormal frame. -/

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

open scoped InnerProductSpace

def spanFrame (U : Frame n m) := U.toLinearMap.range

theorem dim_frame (U : Frame n m) : finrank ℝ (spanFrame U) = m := by
  rw [spanFrame,LinearMap.finrank_range_of_inj (f := U.toLinearMap) U.injective]
  exact finrank_euclideanSpace_fin

theorem frame_project (U : Frame n m) (x : Euclid n) :
    (spanFrame U).starProjection x = U (pull U x) := by
  let P := spanFrame U
  have hm : P.starProjection x ∈ P := by rw [P.starProjection_apply]; exact Subtype.property _
  obtain ⟨z,hz⟩ := hm
  have hz' : U z = P.starProjection x := hz
  suffices hz0 : z = pull U x by rw [←hz0];exact hz'.symm
  ext i
  have h := (P.mem_orthogonal' _).mp (P.sub_starProjection_mem_orthogonal x)
    (U (unit i)) ⟨unit i,rfl⟩
  rw [inner_sub_left,←hz',U.inner_map_map,unit_right,←pull_l,unit_right] at h
  exact (sub_eq_zero.mp h).symm

theorem frame_norm (U : Frame n m) (x : Euclid n) :
    ‖(spanFrame U).starProjection x‖ = ‖pull U x‖ := by rw [frame_project,U.norm_map]

def tailFrame (r : ℕ) : Frame (r+1) r where
  toFun x := Gauss.cons r (0,x)
  map_add' x y := by
    rw [show (0,x+y) = ((0,x) : ℝ × Euclid r) + (0,y) by simp,map_add]
  map_smul' c x := by
    rw [show (0,c • x) = c • ((0,x) : ℝ × Euclid r) by simp,map_smul]; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    simp [Gauss.cons]

theorem frame_tail (v : Euclid (r+1)) (hv : ‖v‖ = 1) :
    ∃ W : Frame (r+1) r, pull W v = 0 := by
  let e : Euclid (r+1) := unit 0
  let T := (ℝ ∙ (e-v))ᗮ.reflection
  have he : T e = v := Submodule.reflection_sub ((norm_unit 0).trans hv.symm)
  refine ⟨T.toLinearIsometry.comp (tailFrame r),?_⟩
  ext i
  rw [←unit_right,pull_l,←he]
  change ⟪T e,T (tailFrame r (unit i))⟫ = _
  rw [T.inner_map_map]
  simp [e,tailFrame,Gauss.cons]

theorem frame_cut (x : Euclid (r+1)) (hx : 0 < ‖x‖) :
    ∃ (v : Euclid (r+1)) (W : Frame (r+1) r), ‖v‖ = 1 ∧ pull W v = 0 ∧
      ⟪v,x⟫ = ‖x‖ ∧ pull W x = 0 := by
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hx.ne']
  obtain ⟨W,hw⟩ := frame_tail v hv
  refine ⟨v,W,hv,hw,?_,?_⟩
  · unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hx.ne']
  rw [←show ‖x‖ • v = x from smul_inv_smul₀ hx.ne' x,map_smul,hw,smul_zero]

theorem pull_zero_iff (U : Frame n m) (v : Euclid n) :
    pull U v = 0 ↔ ∀ x, ⟪v,U x⟫ = 0 := by
  simp_rw [←pull_l]
  exact ⟨fun h _ => by rw [h,inner_zero_left],fun h => by
    have e := h (pull U v)
    rwa [inner_self_eq_zero] at e⟩

