module

public import PeakReview.Proofs.Window

/-! Determinant extrema on the real entry cube and scaled column bounds. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem compact_fits {F : Rows n} (h : ∀ i, IsCompact (F i)) :
    IsCompact {A : Plant n | fits F A} := isCompact_pi_infinite h

theorem det_range_compact (n : ℕ) :
    IsCompact {v : ℝ | ∃ A : Plant n, fits (prior n 1) A ∧ v = |A.det|} := by
  have hc := compact_fits (F := prior n 1) fun i => (prior_good n zero_le_one i).2.1
  have hi := hc.image ((continuous_id (X := Plant n)).matrix_det.abs)
  simpa [Set.image, eq_comm] using hi

theorem det_range (n : ℕ) :
    H n = sSup {v : ℝ | ∃ A : Plant n, fits (prior n 1) A ∧ v = |A.det|} := by
  by_cases hn : n = 0
  · subst n
    have he : {v : ℝ | ∃ A : Plant 0, fits (prior 0 1) A ∧ v = |A.det|} = {1} := by
      ext v
      constructor
      · rintro ⟨A, _, rfl⟩
        simp [Matrix.det_eq_one_of_card_eq_zero (A := A) (by simp)]
      · rintro (rfl : v = 1)
        exact ⟨1, fun i => Fin.elim0 i, by simp⟩
    rw [he, csSup_singleton]
    simp [H]
  · exact ite_eq_right hn

theorem cube_det (A : Plant n) (ha : fits (prior n 1) A) : |A.det| ≤ H n := by
  rw [det_range]
  exact le_csSup (det_range_compact n).bddAbove ⟨A,ha,rfl⟩

theorem det_attained (n : ℕ) : ∃ A : Plant n, fits (prior n 1) A ∧ H n = |A.det| := by
  rw [det_range]
  exact (det_range_compact n).sSup_mem ⟨_,0,fits_zero n zero_le_one,rfl⟩

theorem H_ge (n : ℕ) : 1 ≤ H n := by
  have h : fits (prior n 1) 1 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  simpa using cube_det _ h

theorem H_nonneg (n : ℕ) : 0 ≤ H n := zero_le_one.trans (H_ge n)

@[simp] theorem H_zero : H 0 = 1 := by simp [H]

@[simp] theorem H_one : H 1 = 1 := by
  obtain ⟨A,hA,e⟩ := det_attained 1
  exact le_antisymm (by rw [e, Matrix.det_fin_one]; exact hA 0 0) (H_ge _)

/-- A zero column cap is allowed. In that case the corresponding column is zero. -/
theorem det_caps (A : Plant n) (c : Vec n) (hc : ∀ i, 0 ≤ c i)
    (ha : ∀ i j, |A i j| ≤ c j) : |A.det| ≤ (∏ j, c j) * H n := by
  let B : Plant n := Matrix.of fun i j => A i j / c j
  have hb : fits (prior n 1) B := by
    intro i j
    change |A i j / c j| ≤ 1
    rw [abs_div, abs_of_nonneg (hc j)]
    rcases (hc j).eq_or_lt with h|h
    · rw [← h]; simp
    exact (div_le_iff₀ h).mpr (by simpa using ha i j)
  have he : A = Matrix.of fun i j => c j * B i j := by
    ext i j
    change A i j = c j * (A i j / c j)
    rcases (hc j).eq_or_lt with h|h
    · rw [← h, zero_mul]; exact abs_nonpos_iff.mp ((ha i j).trans_eq h.symm)
    exact (mul_div_cancel₀ _ h.ne').symm
  have hp := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hc i)
  rw [he, Matrix.det_mul_row, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (cube_det B hb) hp

variable {k : ℕ} {D : ℝ}

theorem front_cap (p : Vec (k+1)) (U : Matrix (Fin (k+1)) (Fin k) ℝ)
    (hp : ∀ i, |p i| ≤ 1) (hD : 0 ≤ D) (hu : ∀ i j, |U i j| ≤ D) :
    |(front p U).det| ≤ D^k * H (k+1) := by
  let c : Vec (k+1) := Fin.cons 1 (fun _ => D)
  have hc (i : Fin (k+1)) : 0 ≤ c i := by
    cases i using Fin.cases <;> simp [c, hD]
  have hm (i j : Fin (k+1)) : |front p U i j| ≤ c j := by
    cases j using Fin.cases
    · simpa [c] using hp i
    · simpa [c] using hu i _
  simpa [Fin.prod_univ_succ, c] using det_caps (front p U) c hc hm

theorem front_product (p : Vec (k+1)) (U : Matrix (Fin (k+1)) (Fin k) ℝ) (V : Plant k) :
    (front p (U * V)).det = (front p U).det * V.det := by
  let W : Plant (k+1) := Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0))
    (fun i => Fin.cons 0 (V i)))
  have h : front p (U * V) = front p U * W := by
    ext i j
    cases j using Fin.cases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, W]
  have hW : W.det = V.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hm : W.submatrix (Fin.succAbove 0) Fin.succ = V := by
      ext; simp [W]
    rw [hm]
    simp [W]
  rw [h, Matrix.det_mul, hW]


theorem front_reduced (p : Vec (n+1)) (U : Matrix (Fin (n+1)) (Fin n) ℝ)
    (hp : ∀ i, |p i| ≤ 1) (hD : 0 ≤ D) (hu : ∀ i j, |U i j| ≤ D)
    (v : Vec n) (hv : v ≠ 0) (hb : ∀ i, |U i ⬝ᵥ v| ≤ 1) :
    |(front p U).det| * ‖v‖ ≤ D^(n-1) * H (n+1) := by
  have hn : 1 ≤ n := by
    by_contra h
    exact hv (funext fun i => False.elim (by have hi := i.isLt; omega))
  obtain ⟨j, hj⟩ := norm_attained hn v
  let a : Vec (n+1) := Fin.cons 0 v
  let W := front p U
  let b := fun i => ∑ l, a l • W i l
  have eb (i) : b i = U i ⬝ᵥ v := by
    simp [b, W, a, Fin.sum_univ_succ, dotProduct, mul_comm]
  let c : Vec (n+1) := Fin.cons 1 (fun l => if l = j then 1 else D)
  have hc (i : Fin (n+1)) : 0 ≤ c i := by
    cases i using Fin.cases <;> simp [c]
    split <;> positivity
  have he (i l : Fin (n+1)) : |W.updateCol j.succ b i l| ≤ c l := by
    cases l using Fin.cases with
    | zero => simpa [Matrix.updateCol, W, c, Ne.symm (Fin.succ_ne_zero j)] using hp i
    | succ l =>
      by_cases h : l = j
      · subst l; simpa [eb, c] using hb i
      simpa [Matrix.updateCol, W, c, h] using hu i l
  have ep : (∏ i, c i) = D^(n-1) := by
    rw [Fin.prod_univ_succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [c, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_mul]
    calc
      _ = ∏ _i ∈ Finset.univ.erase j, D := Finset.prod_congr rfl fun i hi =>
          ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp [Finset.card_erase_of_mem]
  have ht := det_caps _ c hc he
  unfold b at ht
  rw [Matrix.det_updateCol_sum, smul_eq_mul, abs_mul, ep, mul_comm] at ht
  simpa [a, hj, W] using ht

theorem front_estimate (p : Vec (k+1)) (U : Matrix (Fin (k+1)) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ)
    (hp : ∀ i, |p i| ≤ 1) (hD : 0 ≤ D) (hu : ∀ i j, |U i j| ≤ D)
    (hv : ∀ i j, |V i j| ≤ 1) :
    |(front p (U * V)).det| ≤ (n.choose k : ℝ) * H (k+1) * H k * D^k := by
  have hk : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hk
  rw [← abs_of_pos hk, ← abs_mul, ← front_minors, abs_of_pos hk]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let bound := D^k * H (k+1) * H k
  calc
    _ ≤ ∑ _f : Fin k ↪ Fin n, bound := by
      refine Finset.sum_le_sum fun f _ => ?_
      rw [abs_mul]
      exact mul_le_mul (front_cap _ _ hp hD fun i j => hu i (f j))
        (cube_det _ (fun i j => hv (f i) j)) (abs_nonneg _)
        (mul_nonneg (pow_nonneg hD _) (H_nonneg _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul,
        Nat.cast_mul]
      dsimp [bound]; ring

