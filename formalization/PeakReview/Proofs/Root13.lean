module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Face13.Part00012

/-! Normalized and discrete checks for terminal root 13. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root13 : verifyTree (termNode 13) 144 (termRoot 13) = true :=
  Lanes.Face13.from_clear (Normal.clear_of_rows Lanes.Face13.domain Dual.Directions.Atlas.R13.checked)

