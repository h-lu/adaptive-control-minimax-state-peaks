module

public import PeakReview.Proofs.Cube

/-! Factorial bounds for determinants, with an entrywise perturbation estimate. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {U e : ℝ} {M N : Plant n}

theorem prod_le (f : Fin n → ℝ) (h : ∀ i, |f i| ≤ U) (s : Finset (Fin n)) :
    |∏ i ∈ s, f i| ≤ U^s.card := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (s := s) (fun _ _ => abs_nonneg _) (fun i _ => h i)).trans_eq
    (by simp)

theorem prod_sub (hU : 1 ≤ U) (he : 0 ≤ e) {f g : Fin n → ℝ}
    (hf : ∀ i, |f i| ≤ U) (hg : ∀ i, |g i| ≤ U) (hd : ∀ i, |f i - g i| ≤ e)
    (s : Finset (Fin n)) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * U^s.card * e := by
  have h0 := zero_le_one.trans hU
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,pow_succ]
    have h1 := mul_le_mul (hf i) ih (abs_nonneg _) h0
    have h2 := mul_le_mul (hd i) (prod_le g hg s) (abs_nonneg _) he
    have h3 := mul_le_mul_of_nonneg_left hU (show 0 ≤ e * U^s.card by positivity)
    rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith

theorem sign_one (σ : Equiv.Perm (Fin n)) : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_le (hm : ∀ i j, |M i j| ≤ U) : |M.det| ≤ n.factorial * U^n := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _σ : Equiv.Perm (Fin n), U^n)
  · apply Finset.sum_le_sum
    intro σ _
    rw [abs_mul,sign_one,one_mul]
    simpa using prod_le (fun i => M (σ i) i) (fun i => hm _ _) Finset.univ
  simp [Fintype.card_perm]

theorem H_fact (n : ℕ) : H n ≤ n.factorial := by
  obtain ⟨M,hm,he⟩ := det_attained n
  rw [he]
  simpa using det_le (M := M) (U := 1) hm

theorem det_sub (hU : 1 ≤ U) (he : 0 ≤ e) (hm : ∀ i j, |M i j| ≤ U)
    (hn : ∀ i j, |N i j| ≤ U) (hd : ∀ i j, |M i j - N i j| ≤ e) :
    |M.det - N.det| ≤ n.factorial * (n * U^n * e) := by
  rw [Matrix.det_apply',Matrix.det_apply',←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _σ : Equiv.Perm (Fin n), (n:ℝ)*U^n*e)
  · apply Finset.sum_le_sum
    intro σ _
    rw [←mul_sub,abs_mul,sign_one,one_mul]
    simpa using prod_sub hU he (f := fun i => M (σ i) i) (g := fun i => N (σ i) i)
      (fun i => hm _ _) (fun i => hn _ _) (fun i => hd _ _) Finset.univ
  simp [Fintype.card_perm]

theorem near_triangular (hU : 1 ≤ U) (he : 0 ≤ e) (hm : ∀ i j, |M i j| ≤ U)
    (hd : ∀ i, |M i i - 1| ≤ e) (hl : ∀ i j, j < i → |M i j| ≤ e) :
    |M.det - 1| ≤ n.factorial * (n * U^n * e) := by
  let N : Plant n := Matrix.of fun i j => if i < j then M i j else if i = j then 1 else 0
  have heq : N.det = 1 := by
    have ht : N.IsUpperTriangular := by
      intro i j hj
      change j < i at hj
      simp [N,hj.ne',not_lt.mpr hj.le]
    simp [Matrix.det_of_isUpperTriangular ht,N]
  rw [←heq]
  apply det_sub hU he hm
  · intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simpa [N,h] using hm i j
    · simpa [N] using hU
    simpa [N,h.ne',not_lt.mpr h.le] using (zero_le_one.trans hU)
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [N,h] using he
  · simpa [N] using hd i
  simpa [N,h.ne',not_lt.mpr h.le] using hl i j h

