module

public import PeakReview.Proofs.MiddleFull
public import PeakReview.Proofs.Edge20.Part00007

/-! Small inputs and reachable endpoints for terminal root 20. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root20 : verifyTree (termNode 20) 144 (termRoot 20) = true :=
  Lanes.Edge20.from_clear Normal.clear20
