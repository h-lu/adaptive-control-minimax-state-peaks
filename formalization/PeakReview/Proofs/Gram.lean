module

public import PeakReview.Proofs.Minors
public import Mathlib.Analysis.Matrix.PosDef

/-! Gram bounds via a trace constraint. Cauchy–Schwarz on ordered minors retains the same dimensions. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem prod_le_of_sum_le {ι : Type} (s : Finset ι) (u : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hn : ∀ i ∈ s, 0 ≤ u i) (hs : ∑ i ∈ s, u i ≤ s.card * a) :
    ∏ i ∈ s, u i ≤ a^s.card := by
  rcases ha.eq_or_lt with e|e
  · subst a
    rw [mul_zero] at hs
    have hu := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hs (Finset.sum_nonneg hn))
    simpa using (Finset.prod_congr (s₂ := s) rfl hu).le
  have hb : (∏ i ∈ s, u i/a) ≤ (∏ i ∈ s, Real.exp (u i/a - 1)) := by
    refine Finset.prod_le_prod₀ (fun i hi => div_nonneg (hn _ hi) ha) fun i _ => ?_
    exact (sub_add_cancel (u i/a) 1).symm.le.trans (Real.add_one_le_exp _)
  rw [Finset.prod_div_distrib, Finset.prod_const, ← Real.exp_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  exact (div_le_one (pow_pos e _)).mp (hb.trans
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_iff₀ e).mpr hs))))

variable {k : ℕ}

theorem gram_le (U : Matrix (Fin k) (Fin n) ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ i, ∑ j, (U i j)^2 ≤ k * a) : (U * Uᵀ).det ≤ a^k := by
  have hp : (U * Uᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose U
  have ht : (U * Uᵀ).trace ≤ k * a := by
    simpa only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,sq] using h
  rw [hp.isHermitian.det_eq_prod_eigenvalues]
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  simpa using prod_le_of_sum_le Finset.univ
    (fun i => (RCLike.ofReal (K := ℝ) (hp.isHermitian.eigenvalues i))) ha
    (fun i _ => by simpa using hp.eigenvalues_nonneg i) (by simpa using ht)

theorem gram_nonneg (U : Matrix (Fin k) (Fin n) ℝ) : 0 ≤ (U * Uᵀ).det := by
  simpa using (posSemidef_self_mul_conjTranspose U).det_nonneg

theorem gram_sum (U : Matrix (Fin k) (Fin n) ℝ) :
    (∑ f : Fin k ↪ Fin n, (U.submatrix id f).det^2) =
      (k.factorial : ℝ) * (U * Uᵀ).det := by
  rw [← ordered_minors]
  apply Finset.sum_congr rfl
  intro f _
  rw [sq,← det_transpose (Uᵀ.submatrix f id)]
  rfl

theorem product_gram (U V : Matrix (Fin k) (Fin n) ℝ) :
    (U * Vᵀ).det^2 ≤ (U * Uᵀ).det * (V * Vᵀ).det := by
  have he : (k.factorial : ℝ) * (U * Vᵀ).det =
      ∑ f : Fin k ↪ Fin n, (U.submatrix id f).det * (V.submatrix id f).det := by
    rw [← ordered_minors]
    exact Finset.sum_congr rfl fun f _ => by rw [← det_transpose (Vᵀ.submatrix f id)];rfl
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← mul_pow,he,sq (k.factorial : ℝ),mul_mul_mul_comm (k.factorial : ℝ),←gram_sum,←gram_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

