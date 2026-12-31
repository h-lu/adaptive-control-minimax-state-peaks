module

public import PeakReview.CorrectionProof.Cover
public import PeakReview.Proofs.BoxSound

/-! Real coverage of both closed halves of every bisection, including zero width. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.CorrectionProof

open FastBox

variable {n : ℕ}

/-- The leaf containing a given real point is inside the original rational box. -/
def ContainsPoint (test : ℕ → Rect n → Bool) (c : Rect n) : Prop :=
  ∀ (x : Vec n), inQ (read c) x →
    ∃ d : Rect n, underBox (read c) (read d) ∧ inQ (read d) x ∧ ∃ tag, test tag d = true

variable {test : ℕ → Rect (n+1) → Bool} {c : Rect (n+1)}

theorem point_split (i : Fin (n+1))
    (hl : ContainsPoint test (left i c)) (hr : ContainsPoint test (right i c)) :
    ContainsPoint test c := by
  intro x hx
  have ho := Boxes.ordered_of_mem hx
  have hw := (ho i).2.1
  have both : underBox (read c) (read (left i c)) ∧
      underBox (read c) (read (right i c)) ∧
      (inQ (read (left i c)) x ∨ inQ (read (right i c)) x) := by
    rw [left_eq, right_eq, update_at, update_at, Span.cut_first, Span.cut_second]
    let m := ((read c i).lo + (read c i).hi) / 2
    have h₁ : (read c i).lo ≤ m := by unfold m; linarith
    have h₂ : m ≤ (read c i).hi := by unfold m; linarith
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨le_rfl, h₁, h₂⟩
      rw [Function.update_of_ne hj]
      exact ho j
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨h₁, h₂, le_rfl⟩
      rw [Function.update_of_ne hj]
      exact ho j
    rcases le_total (x i) (m : ℝ) with hi | hi
    · left
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ⟨(hx i).1, hi⟩
      rw [Function.update_of_ne hj]
      exact hx j
    right
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨hi, (hx i).2⟩
    rw [Function.update_of_ne hj]
    exact hx j
  obtain ⟨hu, hv, hh | hh⟩ := both
  · obtain ⟨d, hd, hm⟩ := hl x hh
    exact ⟨d, Boxes.under_trans hu hd, hm⟩
  obtain ⟨d, hd, hm⟩ := hr x hh
  exact ⟨d, Boxes.under_trans hv hd, hm⟩

theorem Covered.contains (h : Covered test c) : ContainsPoint test c := by
  induction h with
  | @close c tag ht =>
    intro x hx
    exact ⟨c, Boxes.ordered_of_mem hx, hx, tag, ht⟩
  | split_box i _ _ hl hr => exact point_split i hl hr

end StatePeaks.Proof.CorrectionProof
