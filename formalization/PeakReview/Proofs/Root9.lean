module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Face9.Part00018

/-! Normalized and discrete checks for terminal root 9. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root9 : verifyTree (termNode 9) 144 (termRoot 9) = true :=
  Lanes.Face9.from_clear (Normal.clear_of_rows Lanes.Face9.domain Dual.Directions.Atlas.R09.checked)

