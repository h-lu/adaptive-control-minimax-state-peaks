module

public import Statement

/-! Bisection preserves all real points of a closed rational box. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Boxes

variable {c d l r : QBox n} {x : Vec n}

theorem under_trans (hc : underBox c d) (hd : underBox d l) : underBox c l := by
  intro i
  exact ⟨(hc i).1.trans (hd i).1,(hd i).2.1,(hd i).2.2.trans (hc i).2.2⟩

theorem in_parent (hl : underBox c l) (hx : inQ l x) : inQ c x := by
  intro i
  exact ⟨(Rat.cast_le.mpr (hl i).1).trans (hx i).1,(hx i).2.trans (Rat.cast_le.mpr (hl i).2.2)⟩

theorem halves (hc : underBox c c) (i : Fin n) (m : ℚ) (hm : (c i).lo < m ∧ m < (c i).hi) :
    let l := Function.update c i ⟨(c i).lo,m⟩
    let r := Function.update c i ⟨m,(c i).hi⟩
    underBox c l ∧ underBox c r ∧ ∀ x, inQ c x ↔ inQ l x ∨ inQ r x := by
  intro l r
  have hl : underBox c l := by
    intro j
    by_cases he : j = i
    · simp [l,he,hm.1.le,hm.2.le]
    simpa only [l,Function.update_of_ne he] using hc j
  have hr : underBox c r := by
    intro j
    by_cases he : j = i
    · simp [r,he,hm.1.le,hm.2.le]
    simpa only [r,Function.update_of_ne he] using hc j
  refine ⟨hl,hr,fun x => ⟨?_,fun h => h.elim (in_parent hl) (in_parent hr)⟩⟩
  intro hx
  rcases le_total (x i) (m:ℝ) with hi|hi
  · left
    intro j
    by_cases he : j = i
    · simpa only [l,he,Function.update_self] using And.intro (hx i).1 hi
    simpa only [l,Function.update_of_ne he] using hx j
  right
  intro j
  by_cases he : j = i
  · simpa only [r,he,Function.update_self] using And.intro hi (hx i).2
  simpa only [r,Function.update_of_ne he] using hx j

theorem rationalSplit : Claim.rationalSplit := by
  intro n w c l r hc h
  unfold qSplit at h
  dsimp only at h
  split at h
  next hm => cases h;exact halves hc _ _ hm
  contradiction

