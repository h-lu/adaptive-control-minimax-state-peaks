module

public import PeakReview.Proofs.BoxSmall.Part074
public import PeakReview.Proofs.BoxExtended.Part043

/-! The two rational low trees at their common absolute depth, including the separate cubic leaf. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem lowTrees : Claim.lowTrees :=
  FastBox.Direct.low_both FastBox.Direct.SmallProof.pass_root FastBox.Direct.ExtendedProof.pass_root

