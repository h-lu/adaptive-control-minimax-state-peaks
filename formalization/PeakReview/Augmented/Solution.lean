module

public import PeakReview.Proofs.Leading

/-! Projected determinant expansion and the uniform leading term. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- (8.9), uniform over plants feasible through the switch. Only in the
earlier case is the last state in this identity an auxiliary image. -/
theorem Target.augmentedExpansion :
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
  ∀ (A : Plant n) (w : Noise n), fits (prior n D) A → legal w →
    let K := capped n D
    let x := state K A w 0
    ∀ t, D^n ≤ magnitude (x (t+n+1)) →
    ∀ s, (s = t+n-1 ∨ s = t+n) → hit x s →
    ∀ B : Plant n, fits (rowsAt (prior n D) K (path K A w 0 s)) B →
    ∀ d : Vec n, ‖d‖ ≤ D → (∀ j < n, |dotProduct d (x (t+j))| ≤ 1) →
      let w₀ := x (t+1) - K (path K A w 0 t) - B *ᵥ x t
      let last := if s = t+n then x (t+n) else B *ᵥ x (t+n-1)
      ‖w₀‖ ≤ 1 ∧
      |dotProduct d last - (-1)^n * (bordered B w₀ d (x t)).det| ≤ C * D^(n-1) := by
  exact Proof.augmentedExpansion

/-- Proposition 8.1 for the specified policy, uniformly over time. -/
theorem Target.leadingPolicy :
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop,
    peak D (capped n D) ≤ ENNReal.ofReal (H (n+1)/2 * D^n + C*D^(n-1)) := by
  exact Proof.leadingPolicy
