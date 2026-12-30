module

public import PeakReview.Proofs.Frames

/-! Placing operators in orthogonal coordinates, with preservation of the sum of squared entries. -/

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

def spread (U : Frame n m) (W : Frame n r) : Op m r →ₗ[ℝ] Op n n where
  toFun L := U.toLinearMap.comp (L.comp (pull W))
  map_add' L M := by ext x; simp
  map_smul' c L := by ext x; simp

theorem spread_apply (U : Frame n m) (W : Frame n r) (L : Op m r) (x : Euclid n) :
    spread U W L x = U (L (pull W x)) := rfl

theorem pack_left (U : Frame n m) (L : Op m r) :
    ‖pack n r (U.toLinearMap.comp L)‖^2 = ‖pack m r L‖^2 := by
  rw [pack_cols,pack_cols];simp

theorem pack_right (W : Frame n r) (L : Op m r) :
    ‖pack m n (L.comp (pull W))‖^2 = ‖pack m r L‖^2 := by
  rw [pack_rows,pack_rows,pull,LinearMap.adjoint_comp,LinearMap.adjoint_adjoint]
  simp

def embedBlock (U : Frame n m) (W : Frame n r) : Frame (n*n) (m*r) where
  toLinearMap := (pack n n).toLinearMap.comp ((spread U W).comp (pack m r).symm.toLinearMap)
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖pack n n (U.toLinearMap.comp (((pack m r).symm z).comp (pull W)))‖^2 = _
    rw [pack_left,pack_right,LinearEquiv.apply_symm_apply]

def blockOp (U : Frame n m) (W : Frame n r) (z : Euclid (m*r)) :=
  spread U W ((pack m r).symm z)

theorem embedded_entry (U : Frame n m) (W : Frame n r) (z : Euclid (m*r)) (i j : Fin n) :
    embedBlock U W z (finProdFinEquiv (i,j)) = mat (blockOp U W z) i j :=
  pack_entry _ _ _

def shot (v : Euclid r) (q : Euclid m) : Op m r :=
  (InnerProductSpace.rankOne ℝ q v).toLinearMap

theorem shot_apply (v : Euclid r) (q : Euclid m) (x : Euclid r) :
    shot v q x = ⟪v,x⟫ • q := rfl

theorem shot_adjoint (v : Euclid r) (q : Euclid m) : LinearMap.adjoint (shot v q) = shot q v := by
  ext x i
  rw [←unit_right,LinearMap.adjoint_inner_left,shot_apply,shot_apply,real_inner_smul_right,
    real_inner_comm x,unit_right,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem shot_entry (v : Euclid r) (q : Euclid m) (i : Fin m) (j : Fin r) :
    mat (shot v q) i j = v j * q i := by
  rw [mat_apply,shot_apply,unit_right,PiLp.smul_apply,smul_eq_mul]

def splitOp (v : Euclid (r+1)) (Y : Frame (r+1) r) :
    Euclid m × Euclid (m*r) →ₗ[ℝ] Op m (r+1) where
  toFun z := shot v z.1 + ((pack m r).symm z.2).comp (pull Y)
  map_add' x y := by
    apply LinearMap.ext; intro u
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,shot_apply,
      LinearMap.comp_apply,smul_add]
    abel
  map_smul' c x := by
    apply LinearMap.ext; intro u
    simp [shot_apply]
    rw [smul_comm]

def splitBlock (v : Euclid (r+1)) (Y : Frame (r+1) r) (m : ℕ) :
    Euclid m × Euclid (m*r) →ₗ[ℝ] Euclid (m*(r+1)) :=
  (pack m (r+1)).toLinearMap.comp (splitOp v Y)

theorem split_square {v : Euclid (r+1)} (hv : ‖v‖ = 1) {Y : Frame (r+1) r} (hy : pull Y v = 0)
    (z : Euclid m × Euclid (m*r)) :
    ‖splitBlock v Y m z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  let L := (pack m r).symm z.2
  have hw : ‖z.2‖^2 = ∑ i, ‖LinearMap.adjoint L (unit i)‖^2 := by
    rw [←pack_rows,LinearEquiv.apply_symm_apply]
  change ‖pack _ _ (shot v z.1 + L.comp (pull Y))‖^2 = _
  rw [pack_rows,hw,EuclideanSpace.real_norm_sq_eq z.1,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add,LinearMap.add_apply,shot_adjoint,shot_apply,unit_right,LinearMap.adjoint_comp,
    LinearMap.comp_apply,pull,LinearMap.adjoint_adjoint]
  change ‖z.1 i • v + Y _‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_left,(pull_zero_iff Y v).mp hy,
    norm_smul,hv,Real.norm_eq_abs,Y.norm_map]
  simp

theorem split_law {v : Euclid (r+1)} (hv : ‖v‖ = 1) {Y : Frame (r+1) r} (hy : pull Y v = 0)
    (m : ℕ) : ((normalLaw m).prod (normalLaw (m*r))).map (splitBlock v Y m) =
      normalLaw (m*(r+1)) := by
  apply Gauss.split_law _ _ (split_square hv hy)
  simp only [Euclid,finrank_euclideanSpace_fin];ring

theorem split_spread (U : Frame n m) (W : Frame n (r+1)) (v : Euclid (r+1))
    (Y : Frame (r+1) r) (q : Euclid m) (z : Euclid (m*r)) :
    blockOp U W (splitBlock v Y m (q,z)) =
      shot (W v) (U q) + blockOp U (W.comp Y) z := by
  unfold blockOp splitBlock
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro x
  rw [spread_apply,LinearMap.add_apply,spread_apply,pull_comp,LinearMap.comp_apply,
    shot_apply,←pull_r]
  change U ((shot v q + ((pack m r).symm z).comp (pull Y)) (pull W x)) = _
  rw [LinearMap.add_apply,LinearMap.comp_apply,shot_apply,map_add,map_smul]

