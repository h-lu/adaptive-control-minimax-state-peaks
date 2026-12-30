module

public import PeakReview.Proofs.PivotProof

/-! Every prescribed corner and both children of each required pivot split. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- Every sign of r, every side of a split endpoint and all 64 row/noise corners. -/
theorem Target.pivotTrees :
  ∀ c, ∀ ep ∈ endpoints c, ∀ s ∈ pivotRoots c ep, ∀ j,
    verifyTree (pivotNode c ep j) 4 s = true := by
  exact Proof.Sparse.Pack.Quartic.pivotTrees
