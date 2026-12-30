module

public import PeakReview.Proofs.Signs
public import PeakReview.Proofs.Gram
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact cube extrema through order five and Hadamard’s bound in every order. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem H_square (n : ℕ) : (H n)^2 ≤ (n : ℝ)^n := by
  obtain ⟨A,hA,e⟩ := signed_max n
  have he (i j) : (A i j)^2 = 1 := by rw [← sq_abs,hA,one_pow]
  have ht := gram_le A (Nat.cast_nonneg n) (by simp [he])
  rw [det_mul,det_transpose] at ht
  rwa [←e,sq_abs,sq]

theorem H_sqrt (n : ℕ) : H n ≤ (Real.sqrt n)^n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact H_square n

theorem H_discrete (hn : 1 ≤ n) (d : ℕ) (h : n^n < (2^(n-1) * (d+1))^2) :
    H n ≤ 2^(n-1) * (d : ℝ) := by
  obtain ⟨A,ha,e⟩ := signed_max n
  obtain ⟨z,hz⟩ := signDet n hn A ha
  have he : H n = ((2:ℝ)^(n-1)) * z.natAbs := by
    rw [←e,hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(n-1))]
    simp
  suffices z.natAbs ≤ d by rw [he];gcongr
  by_contra! hc
  have hu := H_square n
  rw [he] at hu
  have h' : (2^(n-1) * z.natAbs)^2 ≤ n^n := by exact_mod_cast hu
  exact h.not_ge (le_trans (by gcongr;omega) h')

theorem H_example (n : ℕ) : |(-2 : ℝ)^n * (1 - n/2)| ≤ H n := by
  let u := fun _ : Fin n => (1:ℝ)
  let v := fun _ : Fin n => (-1/2:ℝ)
  let A : Plant n := (-2 : ℝ) • (1 + replicateCol Unit u * replicateRow Unit v)
  have hA : fits (prior _ 1) A := by
    intro i j
    simp [A,u,v,Matrix.mul_apply,Matrix.one_apply]
    split <;> norm_num
  have e : A.det = (-2:ℝ)^n * (1 - n/2) := by
    unfold A
    rw [Matrix.det_smul,Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u v]
    simp [u,v,dotProduct]
    ring
  rw [←e]
  exact cube_det A hA

theorem H_two : H 2 = 2 := by
  have h := H_double (show 1 ≤ 1 by decide)
  rw [H_one] at h
  have hu := H_discrete (n := 2) (by decide) 1 (by decide)
  norm_num at h hu
  exact le_antisymm hu h

theorem H_three : H 3 = 4 := by
  have h := H_double (show 1 ≤ 2 by decide)
  rw [H_two] at h
  have hu := H_discrete (n := 3) (by decide) 1 (by decide)
  norm_num at h hu
  exact le_antisymm hu h

theorem H_four : H 4 = 16 := by
  have h := H_example 4
  have hu := H_discrete (n := 4) (by decide) 2 (by decide)
  norm_num at h hu
  exact le_antisymm hu h

theorem H_five : H 5 = 48 := by
  have h := H_example 5
  have hu := H_discrete (n := 5) (by decide) 3 (by decide)
  norm_num at h hu
  exact le_antisymm hu h

theorem maximal : Claim.maximal :=
  ⟨H_zero,H_one,H_two,H_three,H_four,H_five,
    fun k => ⟨cube_det,signed_max k,H_ge k,H_sqrt k,H_double⟩⟩

