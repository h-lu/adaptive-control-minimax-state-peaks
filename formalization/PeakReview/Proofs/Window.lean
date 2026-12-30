module

public import PeakReview.Proofs.Minors

/-! The telescoping determinant identity for consecutive states (Lemma 6.1). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {k : ℕ}

theorem front_add (p q : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin k) ℝ) :
    (front p A).det + (front q A).det = (front (p+q) A).det := by
  simp only [front_expand, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem front_smul (c : ℝ) (p : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin k) ℝ) :
    c * (front p A).det = (front (c • p) A).det := by
  simp only [front_expand, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem front_pivot (r : ℝ) (A : Matrix (Fin (k+1)) (Fin k) ℝ) :
    (front (fun i => if i.val = 0 then r else 0) A).det =
      r * (A.submatrix Fin.succ id).det := by
  rw [front_expand, Finset.sum_eq_single 0]
  · simp [Fin.succAbove_zero]
  · intro i _ hi
    simp [show i.val ≠ 0 from fun e => hi (Fin.ext e)]
  · simp

variable (d x : ℕ → Vec n) (R : ℕ → ℝ)

def tailCols (j k : ℕ) : Matrix (Fin (k+1)) (Fin k) ℝ :=
  Matrix.of fun i c => d (j+i.val) ⬝ᵥ x (j+c.val.succ) / R (j+c.val.succ)

def windowDet (j k : ℕ) : ℝ :=
  (front (fun i => d (j+i.val) ⬝ᵥ x j) (tailCols d x R j k)).det

theorem block_det (j k : ℕ) (hk : n - j = k) :
    (block d x R j).det = (front
      (fun i => (if i.val = 0 then R (j+1) else 0) - d (j+i.val) ⬝ᵥ x j)
      (tailCols d x R j k)).det := by
  subst k
  congr 1
  ext i c
  cases c using Fin.cases with
  | zero => simp [block]
  | succ c => simp [block, tailCols]

theorem window_step (j k : ℕ) (hk : n = j+k+1) (hr : R (j+1) ≠ 0) :
    windowDet d x R j (k+1) + (block d x R j).det = windowDet d x R (j+1) k := by
  rw [block_det d x R j (k+1) (by omega), windowDet, front_add]
  simp only [Pi.add_def, add_sub_cancel]
  rw [front_pivot]
  let p : Vec (k+1) := fun i => d (j+1+i.val) ⬝ᵥ x (j+1) / R (j+1)
  have he : (tailCols d x R j (k+1)).submatrix Fin.succ id =
      front p (tailCols d x R (j+1) k) := by
    ext i c
    cases c using Fin.cases with
    | zero =>
      simp only [submatrix_apply, id_eq, front_zero, p, tailCols, of_apply,
        Fin.val_succ, Fin.val_zero, Nat.succ_eq_add_one]
      rw [show j + (i.val + 1) = j+1+i.val by omega]
    | succ c =>
      simp only [submatrix_apply, id_eq, front_succ, tailCols, of_apply,
        Fin.val_succ, Nat.succ_eq_add_one]
      rw [show j + (i.val+1) = j+1+i.val by omega,
        show j + (c.val+1+1) = j+1+(c.val+1) by omega]
  have ep : R (j+1) • p = fun i : Fin (k+1) => d (j+1+i.val) ⬝ᵥ x (j+1) := by
    ext
    simp [p, mul_div_cancel₀ _ hr]
  rw [he, front_smul, ep]
  rfl

theorem window_start : windowDet d x R 0 n = 0 := by
  let U : Matrix (Fin (n+1)) (Fin n) ℝ := Matrix.of fun i => d i.val
  let V : Matrix (Fin n) (Fin (n+1)) ℝ := Matrix.of fun i =>
    Fin.cons (x 0 i) (fun j : Fin n => x j.val.succ i / R j.val.succ)
  have he : front (fun i => d (0+i.val) ⬝ᵥ x 0) (tailCols d x R 0 n) = U * V := by
    ext i j
    cases j using Fin.cases with
    | zero => simp [U, V, Matrix.mul_apply, dotProduct]
    | succ j =>
      simp [U, V, Matrix.mul_apply, tailCols, dotProduct, Finset.sum_div, mul_div_assoc]
  rw [windowDet, he, det_short_product]

theorem window_aux (hr : ∀ i ≤ n, 0 < R (i+1)) (j k : ℕ) (hk : n = j+k) :
    R (n+1) = windowDet d x R j k + ∑ i ∈ Finset.range (k+1), (block d x R (j+i)).det := by
  induction k generalizing j with
  | zero =>
    have hj : j = n := by omega
    subst j
    rw [Finset.sum_range_one, Nat.add_zero, block_det _ _ _ _ 0 (by omega)]
    simp [windowDet]
  | succ k ih =>
    have hs := window_step d x R j k (by omega) (hr j (by omega)).ne'
    rw [Finset.sum_range_succ', ih (j+1) (by omega), ← hs, Nat.add_zero]
    have hh : (∑ i ∈ Finset.range (k+1), (block d x R (j + (i+1))).det) =
        ∑ i ∈ Finset.range (k+1), (block d x R (j+1+i)).det := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show j + (i+1) = j+1+i by omega]
    rw [hh, Nat.add_zero j]
    abel

theorem window : Claim.window := by
  intro n _ d x R hr
  have e := window_aux d x R hr 0 n (by omega)
  rw [window_start, zero_add] at e
  rw [e]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]

