module

public import PeakReview.Proofs.CapAction
public import PeakReview.Proofs.Observation

/-! Rows from scaled dual maximizers and scaled half-differences, on both sides of the switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

theorem mag_ge (v : Vec n) : 1 ≤ magnitude v := le_max_left _ _
theorem mag_pos (v : Vec n) : 0 < magnitude v := zero_lt_one.trans_le (mag_ge v)
theorem mag_norm (v : Vec n) : ‖v‖ ≤ magnitude v := le_max_right _ _

theorem scale {b v : ℝ} (hv : 0 ≤ v) (h : v ≤ b) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, r*b = v := by
  rcases eq_or_lt_of_le (hv.trans h) with he|hb
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  exact ⟨v/b,⟨div_nonneg hv hb.le,(div_le_one hb).mpr h⟩,div_mul_cancel₀ _ hb.ne'⟩

theorem scale_row {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) {d : Vec n} :
    ‖r • d‖ ≤ ‖d‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hr.2

theorem cap_witness (hD : 0 < D) (hd : d ∈ box n D)
    (h : magnitude (x (t+1))-1 ≤ capDual D x t d) :
    ∃ e : Vec n, ‖e‖ ≤ D ∧ e ⬝ᵥ x t = magnitude (x (t+1))-1 ∧
      ∀ j ∈ available D x t,
        |e ⬝ᵥ x j| ≤ 1 + magnitude (x (t+1))/(capAlpha n * D^(t-j)) := by
  let R := magnitude (x (t+1))
  let f := fun j => capAlpha n * D^(t-j) * max (|d ⬝ᵥ x j|-1) 0
  have hf (j) (_ : j ∈ available D x t) : 0 ≤ f j :=
    mul_nonneg (bound_pos hD n t j).le (le_max_right _ _)
  have hs := Finset.sum_nonneg hf
  change R-1 ≤ d ⬝ᵥ x t - ∑ j ∈ available D x t, f j at h
  obtain ⟨r,hr,he⟩ := scale (sub_nonneg.mpr (mag_ge (x (t+1)))) (b := d ⬝ᵥ x t) (by linarith)
  refine ⟨r • d,(scale_row hr).trans ((norm_iff hD.le).mpr hd),
    by rw [smul_dotProduct,smul_eq_mul,he],?_⟩
  intro j hj
  have hh : f j ≤ d ⬝ᵥ x t := by
    have h1 := Finset.single_le_sum hf hj
    have h2 : 1 ≤ R := mag_ge _
    linarith
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg hr.1]
  have hb := mul_le_mul_of_nonneg_left hh hr.1
  rw [he] at hb
  rw [←sub_le_iff_le_add',le_div_iff₀ (bound_pos hD n t j)]
  have hu := mul_le_mul_of_nonneg_left
    (le_max_left (|d ⬝ᵥ x j|-1) 0) (mul_nonneg hr.1 (bound_pos hD n t j).le)
  have hz := mul_le_mul_of_nonneg_right hr.2 (bound_pos hD n t j).le
  unfold f at hb
  linarith

variable {K : Policy n} {A : Plant n} {w : Noise n}

theorem after_witness (hn : 1 ≤ n) (hD : 0 ≤ D) (ha : fits (prior n D) A) (hw : legal w)
    (he : command K A w t = predict (info D K A w t) (state K A w 0 t)) :
    let x := state K A w 0
    let F := info D K A w t
    ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ x t = magnitude (x (t+1))-1 ∧
      (∀ j < t, |d ⬝ᵥ x j| ≤ 1) ∧
      ∃ i, ∃ f ∈ F i, ∃ g ∈ F i, ∃ r ∈ Set.Icc (0 : ℝ) 1, d = (r/2) • (f-g) := by
  intro x F
  have hf : fits F A := fits_path _ _ ha hw t
  have hg := info_good hD K ha hw t
  obtain ⟨i,hi⟩ := norm_attained hn (x (t+1))
  have hr : magnitude (x (t+1))-1 ≤ rad (evals (F i) (x t)) := by
    have h1 : 0 ≤ rad (evals (F i) (x t)) :=
      (abs_nonneg _).trans (mid_bound (hg i).2.1 (hf i) (x t))
    apply sub_le_iff_le_add.mpr
    apply max_le (by linarith)
    rw [←hi,show x (t+1) = A *ᵥ x t + command K A w t + w t from state_succ ..,he]
    exact centered_step hg hf (hw t) _ _
  have hc := eval_compact (hg i).2.1 (x t)
  have hn' := eval_ne (hg i).1 (x t)
  obtain ⟨f,hf',ef⟩ := hc.sSup_mem hn'
  obtain ⟨g,hg',eg⟩ := hc.sInf_mem hn'
  let d := (1/2:ℝ) • (f-g)
  have ed : d ⬝ᵥ x t = rad (evals (F i) (x t)) := by
    rw [show d = _ from rfl,smul_dotProduct,sub_dotProduct,smul_eq_mul]
    change f ⬝ᵥ x t = _ at ef
    change g ⬝ᵥ x t = _ at eg
    rw [ef,eg,rad];ring
  let m := (1/2:ℝ) • (f+g)
  have hm : m+d ∈ F i ∧ m-d ∈ F i := by
    unfold m d
    rw [show (1/2:ℝ) • (f+g) + (1/2:ℝ) • (f-g) = f by module,
      show (1/2:ℝ) • (f+g) - (1/2:ℝ) • (f-g) = g by module]
    exact ⟨hf',hg'⟩
  obtain ⟨hd,ho⟩ := (pair_iff D (past K (path K A w 0 t)) i m d).mp hm
  obtain ⟨r,hrr,er⟩ := scale (sub_nonneg.mpr (mag_ge (x (t+1)))) (hr.trans_eq ed.symm)
  refine ⟨r • d,(scale_row hrr).trans ?_,by rw [smul_dotProduct,smul_eq_mul,er],?_,
    i,f,hf',g,hg',r,hrr,by unfold d;module⟩
  · exact (norm_iff hD).mpr fun j => (le_add_of_nonneg_left (abs_nonneg _)).trans (hd j)
  intro j hj
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg hrr.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) hrr.2).trans
  have hn := past_mem K A w 0 hj (Nat.zero_le _)
  rw [List.drop_zero] at hn
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (ho _ hn)

