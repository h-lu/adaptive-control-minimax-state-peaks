module

public import PeakReview.Proofs.ThreeRate

/-! Integral divisibility for signs and its low-dimensional consequences. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The divisibility argument at the end of §8 complements the cube maximum. -/
theorem Target.signDet :
  ∀ k : ℕ, 1 ≤ k → ∀ M : Plant k, (∀ i j, |M i j| = 1) →
    ∃ z : ℤ, M.det = 2^(k-1) * (z : ℝ) := by
  exact Proof.signDet

/-- The sharpened three-dimensional order in the concluding paragraph of §8. -/
theorem Target.threeRate :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℝ in atTop, gamma 3 D ≠ ⊤ ∧
    |(gamma 3 D).toReal - 8*D^3| ≤ C * D^2 := by
  exact Proof.threeRate
