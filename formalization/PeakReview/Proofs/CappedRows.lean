module

public import PeakReview.Proofs.CapWitness

/-! A single witness description for resets, capped predictions and all later midpoint steps. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {K : Policy n} {A : Plant n} {w : Noise n}

theorem before_cost (hn : 1 ≤ n) (hD : 0 ≤ D) (ha : fits (prior n D) A) (hw : legal w)
    (he : command K A w t = -∑ j ∈ available D (state K A w 0) t,
      a j • (state K A w 0 (j+1) - command K A w j)) :
    magnitude (state K A w 0 (t+1))-1 ≤ capCost D (state K A w 0) t a := by
  let x := state K A w 0
  let I := available D x t
  let z := remainder D x t a
  have ht (j : ℕ) : state K A w 0 (j+1) - command K A w j = A *ᵥ x j + w j := by
    rw [state_succ]; unfold command x; abel
  have eq : state K A w 0 (t+1) = A *ᵥ z - ∑ j ∈ I, a j • w j + w t := by
    simp_rw [ht,smul_add,Finset.sum_add_distrib] at he
    unfold command at he
    rw [state_succ,he]
    unfold z remainder
    rw [mulVec_sub,mulVec_sum]
    simp only [mulVec_smul,I,x]
    abel
  rw [cost_eq]
  apply sub_le_iff_le_add.mpr
  have hc : 0 ≤ D * (∑ i, |z i|) + ∑ j ∈ I, |a j| := by positivity
  apply max_le (le_add_of_nonneg_left hc)
  obtain ⟨i,hi⟩ := norm_attained hn (x (t+1))
  rw [←hi]
  unfold x
  rw [eq,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ((abs_coord _ _).trans (hw t))
  · rw [mulVec,dotProduct,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_coord _ _).trans (hw j))

theorem row_growth (hD : 1 ≤ D) (hd : ‖d‖ ≤ D) (he : d ⬝ᵥ x t = magnitude (x (t+1))-1) :
    magnitude (x (t+1)) ≤ 1+n*D*‖x t‖ ∧
    1+n*D*‖x t‖ ≤ ((n:ℝ)+1)*D*magnitude (x t) := by
  have hp := zero_le_one.trans hD
  constructor
  · have h := (le_abs_self _).trans (dot_bound d (x t))
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))
      (norm_nonneg (x t))
    linarith
  have h1 := one_le_mul_of_one_le_of_one_le hD (mag_ge (x t))
  have h2 := mul_le_mul_of_nonneg_left (mag_norm (x t)) (mul_nonneg (Nat.cast_nonneg n) hp)
  linarith

end Cap

open Cap in
theorem cappedRows : Claim.cappedRows := by
  intro n hn D hD A w ha hw K x t R F
  have hp := zero_lt_one.trans_le hD
  have he := action D A w t
  dsimp only at he
  have hfit : fits (info D K A w t) A := fits_path K 0 ha hw t
  by_cases hs : ∃ s ≤ t, largeMinor x s
  · rw [ite_eq_left hs,onRows,ite_eq_left (pop_of_fits hfit)] at he
    obtain ⟨d,hd,ed,hj,hf⟩ := after_witness (by omega) hp.le ha hw he
    obtain ⟨h1,h2⟩ := row_growth hD hd ed
    refine ⟨h1,h2,d,hd,ed,?_,fun _ => ⟨hj,hf⟩⟩
    intro j hm
    exact (hj j (available_lt hm)).trans (le_add_of_nonneg_right
      (div_nonneg (mag_pos _).le (bound_pos hp n t j).le))
  rw [ite_eq_right hs] at he
  obtain ⟨d,hd,ec⟩ := (capDuality n hn D hp x t).2.1
  have hb := before_cost (by omega) hp.le ha hw he
  obtain ⟨e,he',ed,hj⟩ := cap_witness hp hd (hb.trans_eq ec)
  obtain ⟨h1,h2⟩ := row_growth hD he' ed
  exact ⟨h1,h2,e,he',ed,hj,fun h => (hs h).elim⟩

