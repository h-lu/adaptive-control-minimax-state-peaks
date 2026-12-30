module

public import PeakReview.Proofs.HighLocal

/-! Entry and leaf arguments for the nonnegative slope. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All real nonnegative-slope inputs are covered. -/
theorem Target.highEntry :
  ∀ p : Trial, p.ready → p.high → inQ highRoot (highPoint p) := by
  exact Proof.Plane.Coeff.highEntry

/-- Each of the eight first closing reasons is required to imply the
uncorrected bound on the original closed box. -/
theorem Target.highLocal :
  ∀ c reason, underBox highRoot c → highLeaf c = some reason →
    ∀ p : Trial, p.ready → p.high → inQ c (highPoint p) → p.excess ≤ 0 := by
  exact Proof.Plane.Coeff.High.highLocal
