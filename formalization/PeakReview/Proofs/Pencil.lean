module

public import PeakReview.Proofs.Border
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! A polynomial identity for the projected Krylov vectors. The leading coefficient cancels by the trace formula. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Polynomial

def negC (v : Vec n) : Fin n → ℝ[X] := fun i => -C (v i)

def pencil (M : Plant n) (d v : Vec n) : ℝ[X] :=
  (border M.charmatrix (negC v) (negC d) 0).det

variable (M : Plant n) (d v : Vec n)

theorem aug_char : (border M v d 0).charpoly = pencil M d v + X*M.charpoly := by
  have he : (border M v d 0).charmatrix =
      border M.charmatrix (negC v) (negC d) X := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [charmatrix_apply,diagonal_apply,negC,Ne.symm (Fin.castSucc_ne_last _)]
  rw [charpoly,he,split_col]
  rfl

theorem pencil_zero : (pencil M d v).coeff 0 = -((-1:ℝ)^n * (border M v d 0).det) := by
  have h := det_eq_sign_charpoly_coeff (border M v d 0)
  rw [Fintype.card_fin,aug_char,coeff_add,coeff_X_mul_zero,add_zero] at h
  rw [h,←mul_assoc,←pow_add,show n+(n+1) = 2*n+1 by omega,pow_succ,pow_mul]
  simp

theorem pencil_top (hn : 1 ≤ n) : (pencil M d v).coeff n = 0 := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : (border M v d 0).trace = M.trace := by
    simp [Matrix.trace,Fin.sum_univ_castSucc]
  rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,Fintype.card_fin,Fintype.card_fin,
    Nat.add_sub_cancel,aug_char,coeff_add] at h
  have he : (X*M.charpoly).coeff n = M.charpoly.coeff (n-1) := by
    convert coeff_X_mul M.charpoly (n-1) using 2
    omega
  rw [he] at h
  linarith

theorem negC_dot : negC d ⬝ᵥ negC v = C (d ⬝ᵥ v) := by
  simp [negC,dotProduct,map_sum]

theorem negC_step :
    negC (M *ᵥ v) + M.charmatrix *ᵥ negC v = (X : ℝ[X]) • negC v := by
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,charmatrix,sub_mulVec]
  have h : (C : ℝ →+* ℝ[X]).mapMatrix M *ᵥ negC v = negC (M *ᵥ v) := by
    ext l
    simp [mulVec,dotProduct,negC,map_sum]
  rw [h,Pi.sub_apply,add_sub_cancel]
  simp [mulVec,dotProduct,Matrix.scalar,diagonal_apply]

theorem pencil_step :
    pencil M d (M *ᵥ v) = X * pencil M d v + M.charpoly * C (d ⬝ᵥ v) := by
  have h := add_image M.charmatrix (negC (M *ᵥ v)) (negC d) 0 (negC v)
  rw [negC_step,negC_dot,zero_add,split_col] at h
  have e := smul_col M.charmatrix (negC v) (negC d) 0 X
  rw [mul_zero] at e
  rw [e,mul_comm (C _)] at h
  exact h.symm

theorem pencil_coeff (k : ℕ) :
    (pencil M d (M^k *ᵥ v)).coeff k = (pencil M d v).coeff 0 +
      ∑ j ∈ Finset.range k, M.charpoly.coeff (j+1) * (d ⬝ᵥ (M^j *ᵥ v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',←mulVec_mulVec,pencil_step,coeff_add,coeff_X_mul,coeff_mul_C,ih,
      Finset.sum_range_succ,add_assoc]

theorem krylov (hn : 1 ≤ n) :
    d ⬝ᵥ (M^(n-1) *ᵥ v) - (-1:ℝ)^n * (border M v d 0).det =
      -(∑ j ∈ Finset.range (n-1), M.charpoly.coeff (j+1) * (d ⬝ᵥ (M^j *ᵥ v))) := by
  have he := pencil_coeff M d v n
  have hl : M.charpoly.coeff n = 1 := by
    simpa [charpoly_natDegree_eq_dim] using M.charpoly_monic.coeff_natDegree
  have hs : Finset.range n = Finset.range (n-1+1) := by rw [Nat.sub_add_cancel hn]
  rw [pencil_top _ _ _ hn,pencil_zero,hs,Finset.sum_range_succ,Nat.sub_add_cancel hn,hl] at he
  linarith

