module

public import PeakReview.PlanarProof.ObservationReal
public import PeakReview.PlanarProof.SignedCases.U0
public import PeakReview.PlanarProof.SignedCases.U1
public import PeakReview.PlanarProof.SignedCases.U2
public import PeakReview.PlanarProof.SignedCases.U3
public import PeakReview.PlanarProof.SignedCases.U4
public import PeakReview.PlanarProof.SignedCases.U5
public import PeakReview.PlanarProof.SignedCases.U6
public import PeakReview.PlanarProof.SignedCases.U7

/-! All mixed domains. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.PlanarProof.SignedCases
open Mesh.Dual

set_option maxRecDepth 65536
set_option maxHeartbeats 68000000

theorem mixed : Claim.mixed := by
  apply Observation.mixed_of_covers
  intro i hi
  fin_cases i
  · exact testu0
  · exact testu1
  · exact testu2
  · exact testu3
  · exact testu4
  · exact testu5
  · exact testu6
  · exact testu7
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

end StatePeaks.Proof.PlanarProof.SignedCases
