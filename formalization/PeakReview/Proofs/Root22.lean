module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Press22.Part00154

/-! Normalized and discrete checks for terminal root 22. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root22 : verifyTree (termNode 22) 144 (termRoot 22) = true :=
  Lanes.Press22.from_clear (Normal.clear_of_rows Lanes.Press22.domain Dual.Directions.Atlas.R22.checked)

