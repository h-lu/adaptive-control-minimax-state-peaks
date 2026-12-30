module

public import PeakReview.Proofs.TwoEnds
public import PeakReview.Proofs.LowResult

/-! Exact two-candidate optimization and the low-slope trees. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Both enclosures, including the separate analytic leaf at the cubic root. -/
theorem Target.lowTrees :
  ∀ e, verifyTree (lowNode e) 126 (lowRoot e) = true := by
  exact Proof.lowTrees

/-- The rational operation in (B.14) bounds the whole real interval
and is sharp after capping. This includes a singleton and the kink itself. -/
theorem Target.twoCandidates :
  ∀ x y l g v c : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ l → l ≤ g → 0 ≤ v →
    IsGreatest ((fun z : ℝ => min (c : ℝ) (z*x+y/max 1 (z+v))) '' Set.Icc (l : ℝ) (g : ℝ))
      (twoEnds x y l g v c : ℝ) := by
  exact Proof.Boxes.twoCandidates
