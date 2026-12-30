module

public import PeakReview.Proofs.MiddleOther
public import PeakReview.Proofs.Press8.Part00288

/-! Small inputs and reachable endpoints for terminal root 8. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root8 : verifyTree (termNode 8) 144 (termRoot 8) = true :=
  Lanes.Press8.from_clear Normal.clear8
