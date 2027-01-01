module

public import PeakReview.PlanarProof.RadiusProof
public import PeakReview.PlanarProof.NearRange
public import PeakReview.CorrectionProof.High
public import PeakReview.PlanarProof.FarRange

/-! All three roots for the unrestricted real interval estimate. -/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof
open CorrectionProof

theorem interval : Claim.interval :=
  interval_of_jobs HighTree.check_root FarRangeTree.check_root NearRangeTree.check_root
