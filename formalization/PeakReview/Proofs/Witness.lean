module

public import PeakReview.Proofs.Midpoint
public import PeakReview.Proofs.Cost

/-! Projected row differences for full and truncated centering on actual controlled paths. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {x : Vec n} {K : Policy n} {A : Plant n} {w : Noise n}

@[simp] theorem past_length (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n) (t : ℕ) :
    (past K (path K A w x t)).length = t := by simp [past]

theorem past_mem (K : Policy n) (A : Plant n) (w : Noise n) (x : Vec n)
    {j i k : ℕ} (hj : j < i) (hk : k ≤ j) :
    (⟨state K A w x j, state K A w x (j+1) - K (path K A w x j)⟩ : Observation n) ∈
      (past K (path K A w x i)).drop k := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [path_succ, past_snoc K (path_ne K A w x i),
      List.drop_append_of_le_length (by rw [past_length]; omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
    · subst j
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    exact List.mem_append_left _ (ih h)

theorem scale_abs {a z : ℝ} (ha : 0 ≤ a) (h : a ≤ |z|) :
    ∃ c : ℝ, |c| ≤ 1 ∧ c * z = a := by
  by_cases hz : z = 0
  · subst z
    rw [abs_zero] at h
    exact ⟨0, by norm_num, by rw [zero_mul]; exact le_antisymm ha h⟩
  refine ⟨a/z, ?_, div_mul_cancel₀ _ hz⟩
  rw [abs_div, abs_of_nonneg ha, div_le_iff₀ (abs_pos.mpr hz), one_mul]
  exact h

theorem projected_witness (hD : 0 ≤ D) {o : List (Observation n)}
    (hp : populated (posterior (prior n D) o)) (i : Fin n) (x : Vec n)
    {v : ℝ} (hv : 0 ≤ v) (hb : v ≤ rad (evals (posterior (prior n D) o i) x)) :
    ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ x = v ∧ ∀ r ∈ o, |d ⬝ᵥ r.regressor| ≤ 1 := by
  have hh := posterior_good (prior_good _ hD) hp i
  obtain ⟨m,d,h1,h2,he⟩ := (rad_greatest hh.1 hh.2.1 x).1
  obtain ⟨hc,ho⟩ := (pair_iff D o i m d).mp ⟨h1,h2⟩
  obtain ⟨c,hc',e⟩ := scale_abs hv (hb.trans_eq he)
  refine ⟨c • d, ?_, by rw [smul_dotProduct, smul_eq_mul, e], ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) hc').trans
    rw [norm_iff hD]
    intro j
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hc j)
  · intro r hr
    rw [smul_dotProduct, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (ho r hr))

theorem centered_step {F : Rows n} (hf : good D F) (ha : fits F A) {e : Vec n}
    (he : ‖e‖ ≤ 1) (x : Vec n) (i : Fin n) :
    |(A *ᵥ x + predict F x + e) i| ≤ rad (evals (F i) x) + 1 := by
  change |A i ⬝ᵥ x + -mid (evals (F i) x) + e i| ≤ _
  rw [← sub_eq_add_neg]
  exact (abs_add_le _ _).trans
    (add_le_add (mid_bound (hf i).2.1 (ha i) x) ((abs_coord _ _).trans he))

theorem centered_path_witness (hn : 1 ≤ n) (hD : 0 ≤ D) (ha : fits (prior n D) A)
    (hw : legal w) (x : Vec n) (K : Policy n) (i k : ℕ)
    (he : K (path K A w x i) =
      predict (posterior (prior n D) ((past K (path K A w x i)).drop k)) (state K A w x i)) :
    ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ state K A w x i = max 1 ‖state K A w x (i+1)‖ - 1 ∧
      ∀ j < i, k ≤ j → |d ⬝ᵥ state K A w x j| ≤ 1 := by
  let z := state K A w x
  let o := (past K (path K A w x i)).drop k
  let F := posterior (prior n D) o
  have hf : fits F A := fits_drop (o := past K (path K A w x i)) (fits_path K x ha hw i) k
  have hg := posterior_good (prior_good _ hD) (pop_of_fits hf)
  obtain ⟨l,hl⟩ := norm_attained hn (z (i+1))
  have hr : 0 ≤ rad (evals (F l) (z i)) :=
    (abs_nonneg _).trans (mid_bound (hg l).2.1 (hf l) (z i))
  have hb : ‖z (i+1)‖ ≤ rad (evals (F l) (z i)) + 1 := by
    rw [← hl]
    dsimp only [z]
    rw [state_succ, he]
    exact centered_step hg hf (hw i) _ _
  obtain ⟨d,hd,ed,ho⟩ := projected_witness hD (pop_of_fits hf) l (z i)
    (sub_nonneg.mpr (le_max_left (1 : ℝ) ‖z (i+1)‖))
    (sub_le_iff_le_add.mpr (max_le (by linarith) hb))
  exact ⟨d,hd,ed, fun _ hj hk => ho _ (past_mem K A w x hj hk)⟩

theorem witnesses : Claim.witnesses := by
  intro n hn D hD K h A w ha hw x i
  by_cases he : K = functional n D
  · subst K
    obtain ⟨d,hd,ed,ho⟩ := centered_path_witness hn hD ha hw 0 (functional n D) i 0
      (by rw [List.drop_zero]; exact functional_eq (pop_of_fits (fits_path _ _ ha hw _)))
    exact ⟨d,hd,ed,fun j hj _ => ho j hj (Nat.zero_le _)⟩
  · have hk := h.resolve_left he
    subst K
    have hu := (midpointActions n hn D hD A w ha hw i).2.2.2.2.2
    obtain ⟨d,hd,ed,ho⟩ := centered_path_witness hn hD ha hw 0 (recent n D) i (i-n) hu
    exact ⟨d,hd,ed,fun j hj h' => ho j hj (h'.resolve_left he)⟩

