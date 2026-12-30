module

public import PeakReview.Proofs.Cube

/-! Euclidean estimates alongside the physical maximum norm. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

def eu (x : Vec n) := ‖(WithLp.toLp 2 x : Euclid n)‖

variable {D : ℝ} {x y : Vec n}

theorem eu_sq (x : Vec n) : eu x ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem eu_nonneg (x : Vec n) : 0 ≤ eu x := norm_nonneg _

@[simp] theorem eu_zero : eu (0 : Vec n) = 0 := by simp [eu]

theorem eu_eq_zero : eu x = 0 ↔ x = 0 := by simp [eu]

theorem eu_smul (t : ℝ) (x : Vec n) : eu (t • x) = |t| * eu x := by
  rw [eu, WithLp.toLp_smul, norm_smul,Real.norm_eq_abs];rfl

theorem eu_add (x y : Vec n) : eu (x+y) ≤ eu x + eu y := by
  rw [eu,WithLp.toLp_add]
  exact norm_add_le _ _

theorem eu_dot (x : Vec n) : x ⬝ᵥ x = eu x ^ 2 := by rw [eu_sq]; simp [dotProduct,sq]

theorem eu_cauchy (x y : Vec n) : |x ⬝ᵥ y| ≤ eu x * eu y := by
  apply le_of_sq_le_sq _ (mul_nonneg (eu_nonneg _) (eu_nonneg _))
  rw [sq_abs,mul_pow,eu_sq,eu_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_le_eu (x : Vec n) : ‖x‖ ≤ eu x := by
  rw [norm_iff (eu_nonneg _)]
  intro i
  apply le_of_sq_le_sq _ (eu_nonneg _)
  rw [sq_abs,eu_sq]
  exact Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem eu_bound (hD : 0 ≤ D) (h : ‖x‖ ≤ D) : eu x ≤ Real.sqrt n * D := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),eu_sq]
  have hu (i) : x i^2 ≤ D^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord _ i).trans h) _
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i

theorem frob_rows (A : Plant n) : sqFrob A = ∑ i, eu (A i)^2 := by simp [sqFrob,eu_sq]

theorem frob_nonneg (A : Plant n) : 0 ≤ sqFrob A := by
  rw [frob_rows]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem frob_transpose (A : Plant n) : sqFrob Aᵀ = sqFrob A := by
  simp only [sqFrob,transpose_apply]
  exact Finset.sum_comm

theorem frob_bound {A : Plant n} (hD : 0 ≤ D) (ha : fits (prior n D) A) :
    sqFrob A ≤ (n * D)^2 := by
  rw [frob_rows]
  have hu (i) : eu (A i)^2 ≤ (Real.sqrt n * D)^2 :=
    pow_le_pow_left₀ (eu_nonneg _) (eu_bound hD ((norm_iff hD).mpr (ha i))) _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    mul_pow,Real.sq_sqrt (by positivity),mul_pow,sq (n : ℝ),mul_assoc]

theorem eu_mulVec (A : Plant n) (x : Vec n) :
    eu (A *ᵥ x) ≤ Real.sqrt (sqFrob A) * eu x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (eu_nonneg _))
  rw [eu_sq,mul_pow,Real.sq_sqrt (frob_nonneg _),frob_rows,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (eu_cauchy _ _) _

theorem eu_vecMul (A : Plant n) (x : Vec n) :
    eu (x ᵥ* A) ≤ Real.sqrt (sqFrob A) * eu x := by
  rw [← mulVec_transpose,← frob_transpose A]
  exact eu_mulVec _ _

