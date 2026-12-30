module

public import PeakReview.Proofs.Tree

/-! An integer midpoint cut preserves the covered real set. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Check

variable {c d l r : Cell n} {x : Vec n} {N : ℤ}

theorem sub_trans (hc : subcell c d) (hd : subcell d l) : subcell c l := by
  intro i
  exact ⟨(hc i).1.trans (hd i).1,(hd i).2.1,(hd i).2.2.trans (hc i).2.2⟩

theorem in_parent (hl : subcell c l) (hx : inCell N l x) : inCell N c x := by
  intro i
  exact ⟨(Int.cast_le.mpr (hl i).1).trans (hx i).1,(hx i).2.trans (Int.cast_le.mpr (hl i).2.2)⟩

theorem cut (hc : subcell c c) (N : ℤ) (i : Fin n) (m : ℤ) (hm : (c i).lo < m ∧ m < (c i).hi) :
    let l := Function.update c i ⟨(c i).lo,m⟩
    let r := Function.update c i ⟨m,(c i).hi⟩
    subcell c l ∧ subcell c r ∧ ∀ x, inCell N c x ↔ inCell N l x ∨ inCell N r x := by
  intro l r
  have hl : subcell c l := by
    intro j
    by_cases he : j = i
    · simp [l,he,hm.1.le,hm.2.le]
    simpa only [l,Function.update_of_ne he] using hc j
  have hr : subcell c r := by
    intro j
    by_cases he : j = i
    · simp [r,he,hm.1.le,hm.2.le]
    simpa only [r,Function.update_of_ne he] using hc j
  refine ⟨hl,hr,fun x => ⟨?_,fun h => h.elim (in_parent hl) (in_parent hr)⟩⟩
  intro hx
  rcases le_total (N*x i) (m:ℝ) with hi|hi
  · left
    intro j
    by_cases he : j = i
    · simpa only [l,he,holdsI,Function.update_self] using And.intro (hx i).1 hi
    simpa only [l,Function.update_of_ne he] using hx j
  right
  intro j
  by_cases he : j = i
  · simpa only [r,he,holdsI,Function.update_self] using And.intro hi (hx i).2
  simpa only [r,Function.update_of_ne he] using hx j

theorem integerSplit : Claim.integerSplit := by
  intro n N w c l r _ hc h
  unfold bisectI at h
  dsimp only at h
  split at h
  next hm => cases h;exact cut hc N _ _ hm
  contradiction

