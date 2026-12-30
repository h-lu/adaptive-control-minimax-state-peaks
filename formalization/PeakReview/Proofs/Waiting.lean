module

public import PeakReview.Proofs.Fixed
public import PeakReview.Proofs.Observation

/-! A Cramer pivot for every failed readiness test (Step 1 of Theorem 7.2). -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Waiting

variable {D : ℝ} {x : ℕ → Vec n}

def denom (n : ℕ) := 4 * (n : ℝ)^(n-1) * n

theorem denom_pos (hn : 1 ≤ n) : 0 < denom n := by
  have : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold denom
  positivity

/-- Start with the identity. A new column represents a past state multiplied
by D. No extremizing basis or inverse is needed. -/
def cols (D : ℝ) (x : ℕ → Vec n) (s : ℕ) (A : Plant n) : Prop :=
  ∀ i, A.col i = axis i ∨ ∃ t < s, A.col i = D • x t

theorem pivot (hn : 1 ≤ n) (hD : 0 < D) {A : Plant n} (ha : 0 < |A.det|)
    {s : ℕ} (hc : cols D x s A) (hf : ¬ ready D x s) :
    ∃ B : Plant n, cols D x (s+1) B ∧ |A.det| * (D / denom n) ≤ |B.det| := by
  unfold ready at hf
  push Not at hf
  obtain ⟨d,hd,hpast,hnow⟩ := hf
  let z := D • x s
  have h1 (i : Fin n) : |(d ᵥ* A) i| ≤ D := by
    rw [vecMul_apply]
    rcases hc i with h|⟨t,ht,h⟩
    · rw [h,dot_axis]; exact (abs_coord _ _).trans hd
    rw [h,dotProduct_smul,smul_eq_mul,abs_mul,abs_of_pos hD]
    exact mul_le_of_le_one_right hD.le (hpast _ ht)
  obtain ⟨k,hk⟩ := norm_attained hn (A.cramer z)
  have hb : |A.det| * (D * |d ⬝ᵥ x s|) ≤ (n:ℝ)*D*|(A.updateCol k z).det| := by
    have hb' := dot_bound (d ᵥ* A) (A.cramer z)
    rw [← dotProduct_mulVec, mulVec_cramer, dotProduct_smul, smul_eq_mul, abs_mul,
      show z = D • x s from rfl, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hD] at hb'
    rw [← cramer_apply, hk]
    exact hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_iff hD.le).mpr h1) (Nat.cast_nonneg n)) (norm_nonneg _))
  refine ⟨A.updateCol k z,?_,?_⟩
  · intro i
    by_cases hi : i = k
    · subst i; exact .inr ⟨s,by omega,by ext; simp [z]⟩
    rw [show (A.updateCol k z).col i = A.col i by ext; simp [hi]]
    rcases hc i with h|⟨t,ht,h⟩
    · exact .inl h
    exact .inr ⟨t,by omega,h⟩
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ (mul_pos hn' hD)
    apply le_trans _ hb
    calc
      _ = |A.det| * (D * (D / (4 * (n:ℝ)^(n-1)))) := by
        unfold denom; field_simp
      _ ≤ _ := by gcongr

theorem pivot_chain (hn : 1 ≤ n) (hD : 0 < D) (m : ℕ)
    (h : ∀ j < m, ¬ ready D x (3+j)) :
    ∃ A : Plant n, cols D x (3+m) A ∧ (D / denom n)^m ≤ |A.det| := by
  induction m with
  | zero =>
    refine ⟨1,fun i => .inl ?_,by simp⟩
    ext; simp [axis,Matrix.one_apply]
  | succ m ih =>
    obtain ⟨A,hc,ha⟩ := ih (fun j hj => h j (by omega))
    have hp := div_pos hD (denom_pos hn)
    obtain ⟨B,hb,he⟩ := pivot hn hD ((pow_pos hp m).trans_le ha) hc (h m (by omega))
    exact ⟨B,hb,by rw [pow_succ]; exact (mul_le_mul_of_nonneg_right ha hp.le).trans he⟩

theorem final_cap (hD : 1 ≤ D) (hx : ∀ j ≤ horizon n, ‖x j‖ ≤ 2*poly n D)
    {A : Plant n} (hc : cols D x (horizon n + 1) A) :
    |A.det| ≤ (2 * poly n 1)^n * H n * D^(n*(n+1)) := by
  have hp := poly_ge n zero_le_one
  have hd := zero_le_one.trans hD
  let C := 2 * poly n 1 * D^(n+1)
  have h1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)
  have hA (i j) : |A i j| ≤ C := by
    change |A.col j i| ≤ C
    rcases hc j with h|⟨t,ht,h⟩
    · rw [h]
      apply le_trans _ h1
      unfold axis; split <;> norm_num
    rw [h, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hd]
    apply (mul_le_mul_of_nonneg_left ((abs_coord _ _).trans (hx t (by omega))) hd).trans
    calc
      _ ≤ D * (2 * (poly n 1 * D^n)) := by gcongr; exact poly_order _ hD
      _ = C := by unfold C; rw [pow_succ]; ring
  apply (det_caps A (fun _ => C) (fun _ => zero_le_one.trans h1) hA).trans_eq
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,C,mul_pow,← pow_mul]
  rw [Nat.mul_comm (n+1) n]
  ring

end Waiting

theorem waitingTime : Claim.waitingTime := by
  intro n hn
  let k := n*(n+1)
  let c := Waiting.denom n
  let b := (2 * poly n 1)^n * H n
  have hn' : 1 ≤ n := by omega
  have hc : 0 < c := Waiting.denom_pos hn'
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (b*c^(k+1))]
    with D hD hl
  intro x hx t ht
  by_contra! hb
  have hd : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨A,hA,h⟩ := Waiting.pivot_chain (x := x) hn' hd (k+1)
    (fun j hj => hb _ (by omega) (by unfold horizon; unfold k at hj; omega))
  rw [show 3+(k+1) = horizon n + 1 by unfold horizon k; omega] at hA
  have he : (D/c)^(k+1) ≤ b*D^k := h.trans (Waiting.final_cap hD hx hA)
  rw [div_pow,div_le_iff₀ (pow_pos hc _),pow_succ D] at he
  exact (mul_lt_mul_of_pos_left hl (pow_pos hd k)).not_ge (by nlinarith only [he])

