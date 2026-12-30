module

public import PeakReview.Proofs.Preceding

/-! The complete switch-time statement for every sufficiently large budget. -/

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

theorem before_action {A : Plant n} {w : Noise n} (ht : ¬∃ s ≤ i, largeMinor (state (capped n D) A w 0) s) :
    let K := capped n D
    let x := state K A w 0
    command K A w i = -∑ j ∈ available D x i,
      takeCap D x i j • (x (j+1) - command K A w j) := by
  have he := action D A w i
  dsimp only at he
  rw [ite_eq_right ht] at he
  exact he

theorem after_action {A : Plant n} {w : Noise n} (ha : fits (prior n D) A) (hw : legal w)
    (ht : ∃ s ≤ i, largeMinor (state (capped n D) A w 0) s) :
    let K := capped n D
    command K A w i = predict (info D K A w i) (state K A w 0 i) := by
  have he := action D A w i
  dsimp only at he
  have hf : fits (info D (capped n D) A w i) A := fits_path _ _ ha hw i
  rw [ite_eq_left ht,onRows,ite_eq_left (pop_of_fits hf)] at he
  exact he

theorem zero_action (h : Large n D) {A : Plant n} {w : Noise n}
    (hr : Track D (state (capped n D) A w 0) d)
    (hb : Big D (state (capped n D) A w 0) t) : command (capped n D) A w t = 0 := by
  have h1 := h.n2
  have ht : ¬∃ s ≤ t, largeMinor (state (capped n D) A w 0) s := by
    rintro ⟨s,hs,hg⟩
    have := not_early h hr hb hg
    omega
  have he : available D (state (capped n D) A w 0) t = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      (available_lt hj).not_ge (local_indices h hr hb le_rfl hj)
  have hh := before_action ht
  dsimp only at hh
  rw [he,Finset.sum_empty,neg_zero] at hh
  exact hh

end Cap

open Cap in
theorem whereSwitch : Claim.whereSwitch := by
  intro n hn
  filter_upwards [eventually_large hn] with D h
  intro A w ha hw K x t hb
  obtain ⟨d,hr,_⟩ := tracked h ha hw
  obtain ⟨s,hs,hg⟩ := timing h hr hb
  exact ⟨zero_action h hr hb,s,hs,hg,fun _ hi _ _ hj => local_indices h hr hb hi hj⟩

