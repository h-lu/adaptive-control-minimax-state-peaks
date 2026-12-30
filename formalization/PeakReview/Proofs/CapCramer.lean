module

public import PeakReview.Proofs.DetError
public import PeakReview.Proofs.CappedRows

/-! Single-column determinant bounds for the preceding regressor and post-switch witnesses. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {M : Plant n} {b : ℝ} {v : Vec n}

theorem one_column (j : Fin n) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hj : ∀ i, |M i j| ≤ b) (hm : ∀ i k, k ≠ j → |M i k| ≤ D) :
    |M.det| ≤ b * D^(n-1) * n.factorial := by
  let c : Vec n := fun k => if k = j then b else D
  have hc (k) : 0 ≤ c k := by unfold c;split <;> assumption
  have he (i k) : |M i k| ≤ c k := by
    by_cases h : k = j
    · subst k;simpa [c] using hj i
    simpa [c,h] using hm i k h
  have hp : (∏ k, c k) = b * D^(n-1) := by
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),show c j = b by simp [c]]
    congr 1
    calc
      _ = ∏ _k ∈ Finset.univ.erase j, D :=
        Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
      _ = _ := by simp [Finset.card_erase_of_mem]
  have h := det_caps M c hc he
  rw [hp] at h
  exact h.trans (mul_le_mul_of_nonneg_left (H_fact n) (by positivity))

theorem cramer_bound (hn : 1 ≤ n) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hm : ∀ i j, |M i j| ≤ D) (hv : ∀ i, |M i ⬝ᵥ v| ≤ b) :
    ‖v‖ * |M.det| ≤ b * D^(n-1) * n.factorial := by
  obtain ⟨j,hj⟩ := norm_attained hn v
  let w := fun i => ∑ k, v k • M i k
  have hw (i) : w i = M i ⬝ᵥ v := by simp [w,dotProduct,mul_comm]
  have ha (i) : |M.updateCol j w i j| ≤ b := by simpa [hw] using hv i
  have hc (i k) (hk : k ≠ j) : |M.updateCol j w i k| ≤ D := by simpa [hk] using hm i k
  have h := one_column j hD hb ha hc
  unfold w at h
  rwa [Matrix.det_updateCol_sum,smul_eq_mul,abs_mul,hj] at h

theorem test_bounded (x : ℕ → Vec n) (t : ℕ) (i j : Fin n) :
    |normalized x t i j| ≤ 1 := by
  let z := x (t+1-n+j.val)
  change |z i / magnitude z| ≤ 1
  rw [abs_div,abs_of_pos (mag_pos z)]
  exact (div_le_one (mag_pos z)).mpr ((abs_coord _ _).trans (mag_norm _))

theorem test_small (hn : 1 ≤ n) (ht : largeMinor x t) (hv : ∀ j ≤ t, |v ⬝ᵥ x j| ≤ 1) :
    ‖v‖ ≤ n.factorial/capDelta n := by
  have he (j : Fin n) : |(normalized x t)ᵀ j ⬝ᵥ v| ≤ 1 := by
    have hn := ht.1
    let z := x (t+1-n+j.val)
    rw [show (normalized x t)ᵀ j = (magnitude z)⁻¹ • z by
      ext i; simp [normalized,z,div_eq_inv_mul],smul_dotProduct,smul_eq_mul,dotProduct_comm,
      abs_mul,abs_inv,abs_of_pos (mag_pos z)]
    exact ((mul_le_of_le_one_right (inv_nonneg.mpr (mag_pos z).le)
      (hv (t+1-n+j.val) (by omega))).trans (inv_le_one_of_one_le₀ (mag_ge _)))
  have h := cramer_bound (M := (normalized x t)ᵀ) hn zero_le_one zero_le_one (fun i j => test_bounded x t j i) he
  rw [det_transpose,one_pow,one_mul,one_mul] at h
  exact (le_div_iff₀ (delta_pos n)).mpr
    ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg v)).trans h)

