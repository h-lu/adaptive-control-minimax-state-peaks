module

public import PeakReview.Proofs.Compute

/-! Alternating real choices and the effective elimination problem. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The weak comparison uses finite attainment. All real next states are quantified. -/
theorem Target.quantifiers :
  ∀ n : ℕ, 1 ≤ n → ∀ (T : ℕ) (D L : ℝ), 0 ≤ D → 0 ≤ L →
    (V n T D ≤ ENNReal.ofReal L ↔ game D L n T 0 [] []) := by
  exact Proof.quantifiers

/-- Effective elimination obligation for the finite epigraph and its normalized graph. -/
theorem Target.eliminate :
  ∃ E G : (ℕ × ℕ) → SignFormula, Computable E ∧ Computable G ∧
    ∀ n : ℕ, 1 ≤ n → ∀ (T : ℕ) (D L : ℝ),
      (holds (E (n,T)) D L ↔ 0 ≤ D ∧ 0 ≤ L ∧ game D L n T 0 [] []) ∧
      (holds (G (n,T)) D L ↔ 0 < D ∧ V n T D ≠ ⊤ ∧ L = (V n T D).toReal / D^n) := by
  exact Proof.Logic.eliminate

/-- The proof only needs eventual constancy of each rational-level test at infinity. -/
theorem Target.tameLevels :
  ∀ n : ℕ, 2 ≤ n →
    let f := fun D : ℝ => (V n (horizon n) D).toReal / D^n
    (∃ B : ℝ, ∀ D : ℝ, 1 ≤ D → |f D| ≤ B) ∧
    ∀ q : ℚ, (∀ᶠ D in atTop, (q : ℝ) ≤ f D) ∨ (∀ᶠ D in atTop, f D < (q : ℝ)) := by
  exact Proof.Logic.tameLevels

/-- Finite part of the limit, with effective isolation before transferring to γ. -/
theorem Target.finiteLeading :
  ∃ compute : ℕ → RootCode, Computable compute ∧
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ,
      Tendsto (fun D : ℝ => (V n (horizon n) D).toReal / D^n) atTop (𝓝 c) ∧
      IsAlgebraic ℚ c ∧ specifies (compute n) c := by
  exact Proof.Logic.finiteLeading
