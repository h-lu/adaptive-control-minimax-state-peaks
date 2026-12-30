module

public import PeakReview.Proofs.Pencil
public import PeakReview.Proofs.Locate

/-! Uniform coefficient bounds on the unit cube and the scale of the augmented determinant. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Augment

open Cap

theorem det_unit {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hm : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (↑(Fintype.card ι).factorial : ℝ) := by
  rw [Matrix.det_apply']
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _σ : Equiv.Perm ι, (1:ℝ))
  · apply Finset.sum_le_sum
    intro σ _
    rw [abs_mul,Finset.abs_prod]
    have h : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
    rw [h,one_mul]
    exact (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg (M (σ i) i))
      (fun i _ => hm _ _)).trans_eq (by simp)
  simp [Fintype.card_perm]

def coeffBound (n : ℕ) : ℝ := 2^n * n.factorial

variable {M : Plant n} {b D : ℝ}

theorem coeff_bound (hm : fits (prior n 1) M) (j : ℕ) (hj : j ≤ n) :
    |M.charpoly.coeff j| ≤ coeffBound n := by
  let k := n-j
  have hk : k ≤ Fintype.card (Fin n) := by simp [k]
  have he := Matrix.charpoly_coeff_eq_sum_minors M k hk
  rw [Fintype.card_fin,show n-k = j by omega] at he
  rw [he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (n.factorial:ℝ))
  · apply Finset.sum_le_sum
    intro s hs
    apply (det_unit (ι := s) (M.submatrix Subtype.val Subtype.val) (fun i j => hm i.val j.val)).trans
    exact_mod_cast Nat.factorial_le (show Fintype.card s ≤ n by
      rw [Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2];omega)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    coeffBound]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n k) (fact_pos _).le

theorem krylov_bound (hn : 1 ≤ n) (hm : fits (prior n 1) M) (hb : 0 ≤ b)
    (d v : Vec n) (hv : ∀ j, j+1 < n → |d ⬝ᵥ (M^j *ᵥ v)| ≤ b) :
    |d ⬝ᵥ (M^(n-1) *ᵥ v) - (-1:ℝ)^n * (border M v d 0).det| ≤
      n * (coeffBound n * b) := by
  rw [krylov _ _ _ hn,abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h0 : 0 ≤ coeffBound n := by unfold coeffBound;positivity
  apply le_trans (b := ∑ _ ∈ Finset.range (n-1), coeffBound n * b)
  · apply Finset.sum_le_sum
    intro i hi
    replace hi := Finset.mem_range.mp hi
    rw [abs_mul]
    exact mul_le_mul (coeff_bound hm _ (by omega)) (hv _ (by omega)) (abs_nonneg _) h0
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)

theorem scale_border (hn : 1 ≤ n) (hD : 0 < D) (M : Plant n) (v d : Vec n) :
    (border (D • M) v d 0).det = D^(n-1) * (border M v d 0).det := by
  let r := join (fun _ : Fin n => (1:ℝ)) D
  let c := join (fun _ : Fin n => D) (1:ℝ)
  have he : (Matrix.of fun i j => r i * border (D • M) v d 0 i j) =
      Matrix.of fun i j => c j * border M v d 0 i j := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [r,c]
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul_column,Matrix.det_mul_row] at hh
  simp only [r,c,Fin.prod_univ_castSucc,join_cast,join_last,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,one_pow,one_mul,mul_one] at hh
  apply mul_left_cancel₀ hD.ne'
  rw [hh,←mul_assoc,←pow_succ',Nat.sub_add_cancel hn]

