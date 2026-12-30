module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Press10.Part00012

/-! Normalized and discrete checks for terminal root 10. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root10 : verifyTree (termNode 10) 144 (termRoot 10) = true :=
  Lanes.Press10.from_clear (Normal.clear_of_rows Lanes.Press10.domain Dual.Directions.Atlas.R10.checked)

