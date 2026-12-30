module

public import PeakReview.Proofs.Effective

/-! Finite-horizon comparison and the effective limiting value. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 7.2, (7.4). The radius cutoff depends only on n. The equality
clause asks for some optimal finite policy with the stated initial action. -/
theorem Target.horizonComparison :
  ∀ n : ℕ, 2 ≤ n → ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ D : ℝ, d₀ ≤ D →
    let N := horizon n
    let ρ := 1 + factor n / D
    V n N D ≤ gamma n D ∧
    gamma n D ≤ ENNReal.ofReal ρ * V n N D ∧
    gamma n D ≠ ⊤ ∧
    ((∃ K : Policy n, through D K N = V n N D ∧ (‖K [0]‖ ≤ 1 ∨ ρ ≤ ‖K [0]‖)) →
      gamma n D = V n N D) := by
  exact Proof.horizonComparison

/-- Theorem 7.2, (7.5). A single total algorithm returns an exact algebraic
specification for each dimension. There is no hypothesis about a first action. -/
theorem Target.effectiveLimit :
  ∃ compute : ℕ → RootCode, Computable compute ∧
    ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ,
      common n c ∧ IsAlgebraic ℚ c ∧ specifies (compute n) c := by
  exact Proof.effectiveLimit
