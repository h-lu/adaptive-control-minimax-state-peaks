module

public import PeakReview.Proofs.MiddleOther
public import PeakReview.Proofs.Press12.Part00247

/-! Small inputs and reachable endpoints for terminal root 12. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root12 : verifyTree (termNode 12) 144 (termRoot 12) = true :=
  Lanes.Press12.from_clear Normal.clear12
