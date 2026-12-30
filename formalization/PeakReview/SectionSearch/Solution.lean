module

public import PeakReview.Proofs.SecAll

/-! Section witnesses for all 72 keys and every ordered section root. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All 4 × 3 × 3 × 2 keys. A witness must be checked even when a multiplier
was obtained from the original search program. Depth eight permits a leaf only. -/
theorem Target.sectionTrees :
  ∀ z, (sectionRoots z).length > 0 ∧ ∀ root ∈ sectionRoots z,
    ∃ w, checkSection z root 8 root.vertices w = true := by
  exact Proof.Sparse.Pack.Section.sectionTrees
