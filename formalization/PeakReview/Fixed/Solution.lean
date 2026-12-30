module

public import PeakReview.Proofs.Fixed
public import PeakReview.Proofs.FourLimit

/-! Theorem 1.3 on fixed-dimensional peaks. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Theorem 1.3, (1.8). The lower bound is already through x_(n+1). -/
theorem Target.fixedBounds :
  ∀ n : ℕ, 2 ≤ n → ∀ D : ℝ, 0 ≤ D →
    ENNReal.ofReal (1 + n * D^n + lowerExtra D * D^(n-1)) ≤ V n (n+1) D ∧
    V n (n+1) D ≤ gamma n D ∧ gamma n D ≤ peak D (functional n D) ∧
    peak D (functional n D) ≤ ENNReal.ofReal (poly n D) ∧
    peak D (recent n D) ≤ ENNReal.ofReal (poly n D) := by
  exact Proof.fixedBounds

/-- Theorem 1.3, (1.9), including the three low-dimensional conclusions. -/
theorem Target.fixedLimits :
  (∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, common n c ∧ IsAlgebraic ℚ c ∧
    (n : ℝ) ≤ c ∧ c ≤ H (n+1) / 2) ∧
  common 2 2 ∧ common 3 8 ∧ ∃ c : ℝ, common 4 c ∧ 16 ≤ c ∧ c ≤ 24 := by
  exact Proof.fixedLimits

/-- Fixed-dimensional order for the minimax peak and functional midpoint. -/
theorem Target.fixedOrder :
  ∀ n : ℕ, 2 ≤ n → ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ D : ℝ in atTop,
    ENNReal.ofReal (b * D^n) ≤ gamma n D ∧
    gamma n D ≤ peak D (functional n D) ∧
    peak D (functional n D) ≤ ENNReal.ofReal (B * D^n) := by
  exact Proof.fixedOrder
