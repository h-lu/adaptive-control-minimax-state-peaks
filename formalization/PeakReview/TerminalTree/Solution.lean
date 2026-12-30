module

public import PeakReview.Proofs.TerminalTrees

/-! The terminal integer trees with fuel and split failures both excluded. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks

variable {n : ℕ}

/-- All 32 signed roots, with one absolute depth limit per root. -/
theorem Target.termTrees :
  ∀ i : Fin 32, verifyTree (termNode i) 144 (termRoot i) = true := by
  exact Proof.Mesh.termTrees
