module

public import PeakReview.Proofs.MiddleOther
public import PeakReview.Proofs.Press18.Part00064

/-! The small-input and reachable endpoint exclusions for terminal root 18. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem root18 : verifyTree (termNode 18) 144 (termRoot 18) = true :=
  Lanes.Press18.from_clear Normal.clear18

