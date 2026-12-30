module

public import PeakReview.Proofs.CapDuality
public import PeakReview.Proofs.Observed

/-! Recovering the capped action at an actual history, including the determinant test before prediction. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Cap

variable {D : ℝ} {x : ℕ → Vec n} {t j : ℕ} {a : ℕ → ℝ} {d : Vec n}

variable {y : ℕ → Vec n} {K : Policy n} {A : Plant n} {w : Noise n}

theorem available_lt (hj : j ∈ available D x t) : j < t :=
  Finset.mem_range.mp (Finset.mem_filter.mp hj).1

theorem available_congr (D : ℝ) (he : ∀ j ≤ t, x j = y j) : available D x t = available D y t := by
  ext j
  simp only [available,Finset.mem_filter,Finset.mem_range]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [he i (Finset.mem_Icc.mp hi).2]

theorem test_congr (he : ∀ j ≤ t, x j = y j) :
    (∃ s ≤ t, largeMinor x s) ↔ (∃ s ≤ t, largeMinor y s) := by
  apply exists_congr
  intro s
  refine and_congr_right fun hs => and_congr_right fun hn => ?_
  have ht : normalized x s = normalized y s := by
    ext i j
    simp only [normalized,Matrix.of_apply,he (s+1-n+j.val) (by omega)]
  rw [ht]

theorem cost_congr (D : ℝ) (he : ∀ j ≤ t, x j = y j) :
    capCost D x t = capCost D y t := by
  funext b
  unfold capCost
  rw [available_congr D he,he t le_rfl]
  have h (i : Fin n) : ∑ j ∈ available D y t, b j * x j i =
      ∑ j ∈ available D y t, b j * y j i :=
    Finset.sum_congr rfl fun j hj => by rw [he j (available_lt hj).le]
  simp_rw [h]

theorem take_congr (D : ℝ) (he : ∀ j ≤ t, x j = y j) : takeCap D x t = takeCap D y t := by
  have hm : minimizesCap D x t = minimizesCap D y t := by
    funext b
    unfold minimizesCap capOk
    rw [cost_congr D he,available_congr D he]
  unfold takeCap
  rw [hm]

theorem obs_get (K : Policy n) (A : Plant n) (w : Noise n) (hj : j < t) :
    (past K (path K A w 0 t))[j]? = some
      ⟨state K A w 0 j,state K A w 0 (j+1) - command K A w j⟩ := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [path_succ,past_snoc K (path_ne _ _ _ _ _)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
    · subst j
      rw [List.getElem?_append_right (by simp),past_length,Nat.sub_self]
      rfl
    rw [List.getElem?_append_left (by simpa),ih h]

def seen (o : List (Observation n)) (z : Vec n) := fun j : ℕ =>
  (o[j]?.map Observation.regressor).getD z

theorem seen_eq (K : Policy n) (A : Plant n) (w : Noise n) (t : ℕ) (j : ℕ) (hj : j ≤ t) :
    seen (past K (path K A w 0 t)) (state K A w 0 t) j = state K A w 0 j := by
  unfold seen
  rcases Nat.eq_or_lt_of_le hj with rfl|hj
  · rw [List.getElem?_eq_none (by simp)];rfl
  rw [obs_get K A w hj];rfl

theorem action (D : ℝ) (A : Plant n) (w : Noise n) (t : ℕ) :
    let K := capped n D
    let x := state K A w 0
    command K A w t =
      if ∃ s ≤ t, largeMinor x s then onRows (info D K A w t) predict (x t)
      else -∑ j ∈ available D x t, takeCap D x t j • (x (j+1) - command K A w j) := by
  intro K x
  let o := past K (path K A w 0 t)
  let y := seen o (x t)
  have ht : ∀ j ≤ t, y j = x j := seen_eq K A w t
  have hl : o.length = t := past_length ..
  change K (path K A w 0 t) = _
  conv => lhs; unfold K capped; rw [compile]
  change (if ∃ s ≤ o.length, largeMinor y s then onRows (info D K A w t) predict (x t)
      else -∑ j ∈ available D y o.length, takeCap D y o.length j •
        (o[j]?.map Observation.residual).getD 0) = _
  simp only [hl,test_congr ht,available_congr D ht,take_congr D ht]
  split
  · rfl
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show o[j]? = _ from obs_get K A w (available_lt hj)]
  rfl

