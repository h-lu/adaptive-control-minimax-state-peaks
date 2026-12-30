module

public import PeakReview.Proofs.Cost

/-! Ordered minor expansion. The sum is over injections, without quotienting by permutations. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {m k : ℕ}

/-- Expand the columns of a rectangular product by multilinearity. -/
theorem det_product_columns (U : Matrix (Fin k) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    (U * V).det = ∑ f : Fin k → Fin n,
      (∏ j, V (f j) j) * (U.submatrix id f).det := by
  let d := (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).toMultilinearMap
  let v := fun (j : Fin k) (r : Fin n) => V r j • U.col r
  have hs : (U * V)ᵀ.row = fun j => ∑ r, v j r := by
    ext i j
    simp [v, row, col, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [← Matrix.det_transpose]
  change d (U * V)ᵀ.row = _
  rw [hs, d.map_sum v]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Matrix.det_transpose]
  exact d.map_smul_univ (fun j => V (f j) j) (fun j => U.col (f j))

theorem det_short_product (U : Matrix (Fin (n+1)) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n+1)) ℝ) : (U * V).det = 0 := by
  rw [det_product_columns]
  apply Finset.sum_eq_zero
  intro f _
  have hn : ¬ Function.Injective f := by
    intro hi
    have he := Fintype.card_le_of_injective f hi
    simp at he
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hn
  rw [Matrix.det_zero_of_column_eq hne (by intro l; simp [he]), mul_zero]

/-- Averaging the expansion over permutations supplies the second determinant.
Compare the row expansion in the local feedback library's FullMinors. -/
theorem ordered_minors (U : Matrix (Fin k) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    (∑ f : Fin k ↪ Fin n, (U.submatrix id f).det * (V.submatrix f id).det) =
      (k.factorial : ℝ) * (U * V).det := by
  let term := fun f : Fin k → Fin n => (U.submatrix id f).det * (V.submatrix f id).det
  have he : (∑ f : Fin k ↪ Fin n, term f) = ∑ f, term f := by
    apply Fintype.sum_of_injective (fun f : Fin k ↪ Fin n => f.toFun)
      (fun _ _ e => Function.Embedding.ext (congrFun e)) _ _ _ (fun _ => rfl)
    intro f hf
    have hn : ¬ Function.Injective f := fun hi => hf ⟨⟨f,hi⟩,rfl⟩
    obtain ⟨i,j,hij,hd⟩ := Function.not_injective_iff.mp hn
    dsimp [term]
    rw [Matrix.det_zero_of_column_eq hd (by intro l; simp [hij]), zero_mul]
  have hp (σ : Equiv.Perm (Fin k)) :
      (∑ f : Fin k → Fin n, (U.submatrix id f).det *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, V (f (σ j)) j)) = (U * V).det := by
    rw [det_product_columns]
    apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin n)))
    intro f
    have hcol : (U.submatrix id (f ∘ σ)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (U.submatrix id f).det := by
      rw [← det_transpose, ← det_transpose (U.submatrix id f), ← Matrix.det_permute]
      rfl
    change _ = (∏ j, V (f (σ j)) j) * (U.submatrix id (f ∘ σ)).det
    rw [hcol]; ring
  change (∑ f : Fin k ↪ Fin n, term f) = _
  rw [he]
  simp only [term, Matrix.det_apply' (V.submatrix _ id), Matrix.submatrix_apply, id_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-- Put a prescribed first column in front of a rectangular array. -/
def front (p : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin m) ℝ) : Matrix (Fin (k+1)) (Fin (m+1)) ℝ :=
  Matrix.of fun i => Fin.cons (p i) (A i)

@[simp] theorem front_zero (p : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin m) ℝ)
    (i : Fin (k+1)) : front p A i 0 = p i := by simp [front]

@[simp] theorem front_succ (p : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin m) ℝ)
    (i : Fin (k+1)) (j : Fin m) : front p A i j.succ = A i j := by simp [front]

theorem front_expand (p : Vec (k+1)) (A : Matrix (Fin (k+1)) (Fin k) ℝ) :
    (front p A).det = ∑ i, (-1 : ℝ)^i.val * p i * (A.submatrix i.succAbove id).det := by
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  have e : (front p A).submatrix i.succAbove Fin.succ = A.submatrix i.succAbove id := by
    ext; simp
  rw [e, front_zero]

theorem front_minors (p : Vec (k+1)) (U : Matrix (Fin (k+1)) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    (∑ f : Fin k ↪ Fin n, (front p (U.submatrix id f)).det * (V.submatrix f id).det) =
      (k.factorial : ℝ) * (front p (U * V)).det := by
  simp only [front_expand, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eu : (U * V).submatrix i.succAbove id = (U.submatrix i.succAbove id) * V := by
    ext; simp [Matrix.mul_apply]
  rw [eu, mul_left_comm (k.factorial : ℝ), ← ordered_minors, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _

