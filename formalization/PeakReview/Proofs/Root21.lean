module

public import PeakReview.Proofs.MiddleFirst
public import PeakReview.Proofs.Face21.Part00023

/-! Normalized and discrete checks for terminal root 21. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root21 : verifyTree (termNode 21) 144 (termRoot 21) = true :=
  Lanes.Face21.from_clear (Normal.clear_of_rows Lanes.Face21.domain Dual.Directions.Atlas.R21.checked)

