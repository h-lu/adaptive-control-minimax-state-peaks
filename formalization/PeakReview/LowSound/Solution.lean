module

public import PeakReview.Proofs.LowLocal

/-! Entry and leaf arguments for the decreasing branch. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The positive lower bound on a uses strict violation. -/
theorem Target.lowEntry :
  ∀ ext p, lowCase ext p → 0 < p.excess → inQ (lowRoot ext) (lowPoint p) := by
  exact Proof.Plane.Coeff.lowEntry

/-- A correction leaf must substantiate the test for any actual violation.
Other leaves rule out a violation, even if a feasible state occupies the box. -/
theorem Target.lowLocal :
  ∀ ext c reason, underBox (lowRoot ext) c → lowLeaf ext c = some reason →
    ∀ p : Trial, lowCase ext p → inQ c (lowPoint p) → 0 < p.excess →
      reason = .correction ∧ ext = true ∧ p.remedy := by
  exact Proof.Plane.Coeff.Low.lowLocal
