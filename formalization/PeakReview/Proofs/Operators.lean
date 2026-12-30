module

public import PeakReview.Proofs.Euclidean
public import PeakReview.Proofs.SliceChoice
public import PeakReview.Proofs.SlabAxis

/-! Orthonormal frames and packed coordinates for operators of any rectangular shape. -/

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

abbrev Op (n m : ℕ) := Euclid m →ₗ[ℝ] Euclid n
abbrev Frame (n m : ℕ) := Euclid m →ₗᵢ[ℝ] Euclid n

def unit (i : Fin n) : Euclid n := EuclideanSpace.single i 1

@[simp] theorem norm_unit (i : Fin n) : ‖unit i‖ = 1 := by
  simp [unit]

@[simp] theorem unit_left (i : Fin n) (x : Euclid n) : ⟪unit i,x⟫ = x i := by
  simp [unit,EuclideanSpace.inner_single_left]

@[simp] theorem unit_right (i : Fin n) (x : Euclid n) : ⟪x,unit i⟫ = x i := by
  rw [real_inner_comm,unit_left]

theorem coord_le (x : Euclid n) (i : Fin n) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

def pull (U : Frame n m) : Op m n := LinearMap.adjoint U.toLinearMap

theorem pull_l (U : Frame n m) (x : Euclid n) (y : Euclid m) :
    ⟪pull U x,y⟫ = ⟪x,U y⟫ := LinearMap.adjoint_inner_left _ _ _

theorem pull_r (U : Frame n m) (x : Euclid n) (y : Euclid m) :
    ⟪y,pull U x⟫ = ⟪U y,x⟫ := LinearMap.adjoint_inner_right _ _ _

theorem pull_comp (U : Frame n m) (W : Frame m r) :
    pull (U.comp W) = (pull W).comp (pull U) :=
  LinearMap.adjoint_comp _ _

@[simp] theorem pull_apply (U : Frame n m) (x : Euclid m) : pull U (U x) = x := by
  ext i
  rw [←unit_left,pull_r,U.inner_map_map,unit_left]

@[simp] theorem pull_id (x : Euclid n) : pull (LinearIsometry.id : Frame n n) x = x := by
  exact pull_apply (LinearIsometry.id : Frame n n) x

def mat : Op n m ≃ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ := Matrix.toEuclideanLin.symm

theorem mat_apply (L : Op n m) (i : Fin n) (j : Fin m) : mat L i j = L (unit j) i := by
  simp [mat,Matrix.toLpLin,LinearMap.toMatrix',unit]

theorem mat_mul (L : Op n m) (x : Vec m) :
    WithLp.toLp 2 ((mat L) *ᵥ x) = L (WithLp.toLp 2 x) := by
  exact congrArg (fun M : Op n m => M (WithLp.toLp 2 x)) (Matrix.toEuclideanLin.apply_symm_apply L)

theorem mat_adj (L : Op n m) (i : Fin n) (j : Fin m) :
    mat (LinearMap.adjoint L) j i = mat L i j := by
  rw [mat_apply,←unit_left,LinearMap.adjoint_inner_right,unit_right,mat_apply]

def flatten (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] Euclid (n*m) where
  toFun A := WithLp.toLp 2 fun i =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun z := Matrix.of fun i j => z (finProdFinEquiv (i,j))
  left_inv A := by ext; simp
  right_inv z := by
    ext i
    exact congrArg z.ofLp (finProdFinEquiv.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack (n m : ℕ) : Op n m ≃ₗ[ℝ] Euclid (n*m) := mat.trans (flatten n m)

theorem pack_entry (L : Op n m) (i : Fin n) (j : Fin m) :
    pack n m L (finProdFinEquiv (i,j)) = mat L i j := by
  exact congrArg (fun p : Fin n × Fin m => mat L p.1 p.2)
    (finProdFinEquiv.symm_apply_apply (i,j))

theorem pack_sq (L : Op n m) : ‖pack n m L‖^2 = ∑ i, ∑ j, (mat L i j)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,←Equiv.sum_comp (finProdFinEquiv (m := n) (n := m)),
    Fintype.sum_prod_type]
  simp only [pack_entry]

theorem pack_cols (L : Op n m) : ‖pack n m L‖^2 = ∑ j, ‖L (unit j)‖^2 := by
  rw [pack_sq,Finset.sum_comm]
  simp only [EuclideanSpace.real_norm_sq_eq,mat_apply]

theorem pack_rows (L : Op n m) : ‖pack n m L‖^2 = ∑ i, ‖LinearMap.adjoint L (unit i)‖^2 := by
  rw [←pack_cols,pack_sq,pack_sq,Finset.sum_comm]
  simp only [mat_adj]

theorem frame_sum (U : Frame n m) : ∑ i, ‖pull U (unit i)‖^2 = m := by
  rw [pull,← pack_rows,pack_cols]
  simp

