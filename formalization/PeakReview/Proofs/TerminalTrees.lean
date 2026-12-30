module

public import PeakReview.Proofs.MiddleRoots
public import PeakReview.Proofs.Root8
public import PeakReview.Proofs.Root12
public import PeakReview.Proofs.Root16
public import PeakReview.Proofs.Root17
public import PeakReview.Proofs.Root18
public import PeakReview.Proofs.Root20
public import PeakReview.Proofs.Root21
public import PeakReview.Proofs.Root22

/-! All 32 absolute depth checks, including both signs on shared boundaries. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

namespace Mesh

theorem termTrees : Claim.termTrees :=
  remaining root8 root12 root16 root17 root18 root20 root21 root22
