module

public import PeakReview.Proofs.MixedRemaining
public import PeakReview.Proofs.MixM4.Part0132
public import PeakReview.Proofs.MixM0Top
public import PeakReview.Proofs.MixedLocal

/-! The twelve original depth-120 checks and their consequence on the real mixed domain. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem mixTrees : Claim.mixTrees :=
  mixed_remaining Fast.M0.checked Fast.M4.checked

theorem mixed : Claim.mixed :=
  mixed_of_trees mixTrees
