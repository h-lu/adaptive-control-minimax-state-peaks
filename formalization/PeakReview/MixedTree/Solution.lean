module

public import PeakReview.Proofs.MixedDone

/-! Recombination of all signed mixed trees at the original depth. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All twelve signed roots. This is a proof obligation, not an evaluated report. -/
theorem Target.mixTrees :
  ∀ i : Fin 12, verifyTree (mixNode i) 120 (mixRoot i) = true := by
  exact Proof.Mesh.mixTrees
