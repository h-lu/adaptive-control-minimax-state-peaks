module

public import PeakReview.Proofs.BoxResult

/-! The high rectangle at its original search depth. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- The source fails on an unresolved node at depth greater than 125.
It may still close an already certified leaf at depth 126. -/
theorem Target.highTree :
  verifyTree highNode 126 highRoot = true := by
  exact Proof.highTree
