module

public import PeakReview.Proofs.BoxHigh.Part228
public import PeakReview.Proofs.LowResult
public import PeakReview.Proofs.PlaneResult

/-! The three closed rational searches supply the interval estimate and the correction for entire real histories. -/

@[expose] public section
noncomputable section

open Filter Matrix
open scoped ENNReal Topology
open Classical

namespace StatePeaks.Proof

variable {n : ℕ}

theorem highTree : Claim.highTree :=
  FastBox.Direct.high_result FastBox.Direct.HighProof.pass_root

theorem boxCover : Plane.Fire.cover :=
  Plane.cover_of_trees highTree lowTrees

theorem interval : Claim.interval :=
  Plane.Coeff.interval_of_coverage boxCover.1 boxCover.2

theorem afterTrigger : Claim.afterTrigger :=
  Plane.Fire.after_of_cover boxCover

theorem oneCorrection : Claim.oneCorrection :=
  Plane.Fire.one_of_cover boxCover

