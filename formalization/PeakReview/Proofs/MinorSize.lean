module

public import PeakReview.Proofs.Mass

/-! Large minors in both factors and the earliest possible switch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {d : ℕ → Vec n} {i k : ℕ}

theorem mass_split (h : Large n D) (hr : Track D x d) {a : Ix n}
    {c : ℝ} (hc : 0 < c) (hh : D^n ≤ c * mass x d t a)
    (he : capDelta n ≤ 1/(c * n.factorial)) :
    capDelta n ≤ |(V x t).det| ∧ capDelta n * D^n ≤ |(W d t a).det| := by
  have hp := h.pos
  have hf := fact_pos n
  have hz : capDelta n * (c*n.factorial) ≤ 1 := (le_div_iff₀ (by positivity)).mp he
  have hl := mul_le_mul_of_nonneg_left hh (delta_pos n).le
  unfold mass at hl
  constructor
  · have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (W_bound hr t a) (abs_nonneg (V x t).det))
      (mul_pos (delta_pos n) hc).le
    apply le_of_mul_le_mul_right _ (pow_pos hp n)
    apply le_trans _ (mul_le_of_le_one_left
      (show 0 ≤ |(V x t).det| * D^n by positivity) hz)
    linarith
  have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (V_bound x t) (abs_nonneg (W d t a).det))
      (mul_pos (delta_pos n) hc).le
  apply le_trans _ (mul_le_of_le_one_left (abs_nonneg (W d t a).det) hz)
  linarith

theorem two_minors (h : Large n D) (hr : Track D x d) (hb : Big D x t) :
    largeMinor x (t+n) ∧ ∃ a : Ix n, capDelta n * D^n ≤ |(W d t a).det| := by
  suffices hs : ∃ a : Ix n, capDelta n ≤ |(V x t).det| ∧
      capDelta n * D^n ≤ |(W d t a).det| by
    obtain ⟨a,hv,hw⟩ := hs
    exact ⟨⟨by omega,hv⟩,a,hw⟩
  rcases le_or_gt ‖x t‖ (K₀ n / D) with h0|h0
  · have := K_pos n
    exact ⟨0,mass_split h hr (by positivity) (reset_mass h hr hb h0) (min_le_left _ _)⟩
  obtain ⟨a,ha⟩ := active_mass h hr hb h0
  exact ⟨a,mass_split h hr (by positivity) ha (min_le_right _ _)⟩

theorem row_after (h : Large n D) (hr : Track D x d) {s : ℕ}
    (hs : largeMinor x s) (hi : s < i) : ‖d i‖ ≤ n.factorial / capDelta n :=
  test_small h.n1 hs (fun _ hj => hr.full i ⟨s,hi.le,hs⟩ _ (hj.trans_lt hi))

theorem not_early (h : Large n D) (hr : Track D x d) (hb : Big D x t)
    {s : ℕ} (hs : largeMinor x s) : t+n-1 ≤ s := by
  by_contra! he
  obtain ⟨a,ha⟩ := (two_minors h hr hb).2
  have hn := h.n2
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : n-1 ≤ (a.succAbove i).val := by
    unfold Fin.succAbove
    split <;> simp [i]
  have hp := h.pos
  have hd := delta_pos n
  have hf := fact_pos n
  have hr' := row_after h hr hs (show s < t+(a.succAbove i).val by omega)
  have hu := one_column (M := (W d t a)ᵀ) i hp.le (div_pos hf hd).le
    (fun j => (abs_coord _ j).trans hr') (fun j k _ => (abs_coord _ j).trans (hr.norm _))
  rw [det_transpose] at hu
  have hh := ha.trans hu
  rw [show D^n = D*D^(n-1) by rw [←pow_succ',Nat.sub_add_cancel h.n1],
    ←mul_assoc,mul_right_comm _ (D^(n-1))] at hh
  exact h.minor.not_ge (le_of_mul_le_mul_right hh (pow_pos hp _))

theorem timing (h : Large n D) (hr : Track D x d) (hb : Big D x t) :
    ∃ s, (s = t+n-1 ∨ s = t+n) ∧ hit x s := by
  by_cases hs : largeMinor x (t+n-1)
  · exact ⟨_,.inl rfl,hs,fun _ hj hj' => hj.not_ge (not_early h hr hb hj')⟩
  refine ⟨_,.inr rfl,(two_minors h hr hb).1,?_⟩
  intro j hj hj'
  exact hs ((show j = t+n-1 by have := not_early h hr hb hj';omega) ▸ hj')

