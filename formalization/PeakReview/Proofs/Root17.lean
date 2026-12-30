module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Face17.Part00078

/-! Normalized and discrete checks for terminal root 17. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root17 : verifyTree (termNode 17) 144 (termRoot 17) = true :=
  Lanes.Face17.from_clear (Normal.clear_of_rows Lanes.Face17.domain Dual.Directions.Atlas.R17.checked)

