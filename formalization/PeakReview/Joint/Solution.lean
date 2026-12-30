module

public import PeakReview.Proofs.Joint

/-! Joint growth of the minimax value in dimension and radius. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 6.2, (6.5) and (6.6). The same two constants work in all regimes.
The three implications impose both formulas at their common endpoints. -/
theorem Target.joint :
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ D : ℝ, 0 ≤ D →
    let a := (n : ℝ) * D
    let s := Real.sqrt n
    let g := (gamma n D).toReal
    let l := Real.log g
    gamma n D ≠ ⊤ ∧ 1 ≤ g ∧
    (0 ≤ a ∧ a ≤ 1 → within b B l a) ∧
    (1 ≤ a ∧ a ≤ s → within b B l (a^2)) ∧
    (s ≤ a → within b B l (n * (1 + Real.log (a / s)))) ∧
    (Real.sqrt (Real.exp 1 * n) ≤ a →
      1 + Real.exp (-3 * (n : ℝ)) * Real.sqrt n.factorial * D^n ≤ g ∧
      g ≤ s * ((n : ℝ)+1)^2 * (s*D)^n) := by
  exact Proof.joint
