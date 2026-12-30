module

public import PeakReview.Proofs.MiddleFull
public import PeakReview.Proofs.Edge16.Part00007

/-! Small inputs and reachable endpoints for terminal root 16. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root16 : verifyTree (termNode 16) 144 (termRoot 16) = true :=
  Lanes.Edge16.from_clear Normal.clear16
