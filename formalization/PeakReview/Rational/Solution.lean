module

public import PeakReview.Proofs.Quadratic

/-! Real coverage and quadratic optimization for rational subdivision. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All points of each rational parent are retained, including the common face. -/
theorem Target.rationalSplit :
  ∀ n : ℕ, ∀ (w : Fin (n+1) → ℚ) (c l r : QBox (n+1)),
    underBox c c → qSplit w c = .branch l r →
    underBox c l ∧ underBox c r ∧ ∀ x, inQ c x ↔ inQ l x ∨ inQ r x := by
  exact Proof.Boxes.rationalSplit

/-- The maximum is over a real interval, including the zero quadratic coefficient. -/
theorem Target.quadratic :
  ∀ x y a : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ a →
    IsGreatest ((fun u : ℝ => u*(x-y*u)) '' Set.Icc 0 (a : ℝ)) (quadraticQ x y a : ℝ) := by
  exact Proof.Boxes.quadratic
