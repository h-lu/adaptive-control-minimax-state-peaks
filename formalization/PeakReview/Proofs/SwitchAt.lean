module

public import PeakReview.Proofs.Witness

/-! Switching after a prescribed prefix, with the true unit strips from the entire segment. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

variable {D : ℝ} {K : Policy n} {A : Plant n} {w : Noise n} {s : ℕ} {h : List (Vec n)}

@[simp] theorem past_len (K : Policy n) (h : List (Vec n)) :
    (past K h).length = h.length-1 := by simp [past]

theorem past_restore (K : Policy n) (hn : h ≠ []) :
    (past K h).map Observation.regressor ++ [lastState h] = h := by
  induction h using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l z ih =>
    by_cases hl : l = []
    · subst l; rfl
    rw [past_snoc K hl, last_snoc, List.map_append, List.map_singleton, ih hl]

theorem switch_before (hn : h ≠ []) (hl : h.length ≤ s) :
    switchAt D K s h = K h := by
  have he := List.length_pos_iff.mpr hn
  unfold switchAt
  rw [compile]
  rw [past_len,ite_eq_left (by omega),past_restore _ hn]

theorem switch_after (hl : s ≤ h.length-1) :
    switchAt D K s h = onRows (rowsAt (prior n D) (switchAt D K s) h) predict (lastState h) := by
  unfold switchAt
  rw [compile]
  rw [past_len,ite_eq_right (not_lt.mpr hl)]
  rfl

theorem past_congr {K' : Policy n}
    (hk : ∀ l : List (Vec n), l ≠ [] → l.length < h.length → K' l = K l) :
    past K' h = past K h := by
  apply List.map_congr_left
  intro j hj
  replace hj := List.mem_range.mp hj
  rw [hk _ (List.ne_nil_of_length_pos (by simp;omega)) (by rw [List.length_take]; omega)]

theorem rows_before (hl : h.length ≤ s+1) :
    rowsAt (prior n D) (switchAt D K s) h = rowsAt (prior n D) K h := by
  unfold rowsAt
  rw [past_congr (K := K) (K' := switchAt D K s) (h := h)
    (fun _ hn ht => switch_before hn (by omega))]

theorem path_policy_congr {x : Vec n} {t : ℕ} {K' : Policy n}
    (hk : ∀ l : List (Vec n), l ≠ [] → l.length ≤ t → K' l = K l) :
    path K' A w x t = path K A w x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path, path, ih (fun l hn ht => hk l hn (by omega)),
      hk _ (path_ne _ _ _ _ _) (by simp)]

theorem switch_path (D : ℝ) (K : Policy n) (A : Plant n) (w : Noise n) {t : ℕ} (ht : t ≤ s) :
    path (switchAt D K s) A w 0 t = path K A w 0 t :=
  path_policy_congr (fun _ hn he => switch_before hn (he.trans ht))

theorem switch_state (D : ℝ) (K : Policy n) (A : Plant n) (w : Noise n) {t : ℕ} (ht : t ≤ s) :
    state (switchAt D K s) A w 0 t = state K A w 0 t :=
  congrArg lastState (switch_path D K A w ht)

theorem switch_witness (hn : 1 ≤ n) (hD : 0 ≤ D) (K : Policy n) (ha : fits (prior n D) A)
    (hw : legal w) (i : ℕ) (hi : s ≤ i) :
    let x := state (switchAt D K s) A w 0
    ∃ d : Vec n, ‖d‖ ≤ D ∧ d ⬝ᵥ x i = magnitude (x (i+1)) - 1 ∧
      ∀ j < i, |d ⬝ᵥ x j| ≤ 1 := by
  let L := switchAt D K s
  have he : L (path L A w 0 i) =
      predict (rowsAt (prior n D) L (path L A w 0 i)) (state L A w 0 i) := by
    rw [show L (path L A w 0 i) = _ from switch_after (D := D) (K := K) (s := s)
      (h := path L A w 0 i) (by simpa using hi)]
    exact ite_eq_left (pop_of_fits (fits_path L 0 ha hw i))
  obtain ⟨d,h1,h2,h3⟩ := centered_path_witness hn hD ha hw 0 L i 0
    (by rw [List.drop_zero]; exact he)
  exact ⟨d,h1,h2,fun j hj => h3 _ hj (Nat.zero_le _)⟩

theorem ready_congr {x y : ℕ → Vec n} (h : ∀ j ≤ s, x j = y j) :
    ready D x s ↔ ready D y s := by
  unfold ready
  have he (d : Vec n) : (∀ j < s, |d ⬝ᵥ x j| ≤ 1) ↔ ∀ j < s, |d ⬝ᵥ y j| ≤ 1 := by
    constructor <;> intro p j hj <;> simpa only [h j hj.le] using p j hj
  simp only [he, h s le_rfl]

