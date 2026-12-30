module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Face11.Part00003

/-! From normalized small-cell exclusion and the remaining reachable batches to the exact depth-144 root. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root11 : verifyTree (termNode 11) 144 (termRoot 11) = true :=
  Lanes.Face11.from_clear (Normal.clear_of_rows Lanes.Face11.domain Dual.Directions.Atlas.R11.checked)

