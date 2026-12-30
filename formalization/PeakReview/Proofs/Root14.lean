module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Press14.Part00013

/-! Normalized and discrete checks for terminal root 14. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root14 : verifyTree (termNode 14) 144 (termRoot 14) = true :=
  Lanes.Press14.from_clear (Normal.clear_of_rows Lanes.Press14.domain Dual.Directions.Atlas.R14.checked)

