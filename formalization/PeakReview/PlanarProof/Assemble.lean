module

public import PeakReview.PlanarProof.Consequences
public import PeakReview.PlanarProof.Radius
public import PeakReview.PlanarProof.AllObservations
public import PeakReview.PlanarProof.AllTerminals
public import PeakReview.PlanarProof.Sections

/-! One proof closure for the four results depending on the online
controller. Both overlap endpoints retain the original two implications. -/

@[expose] public section

namespace StatePeaks.Proof.PlanarProof

theorem branches : Claim.branches :=
  all_branches interval SignedCases.mixed SignedCases.terminal Sections.sectionTrees

theorem storage : Claim.storage :=
  Plane.Blocks.store branches

theorem plane : Claim.plane :=
  planar interval storage

theorem firstActions : Claim.firstActions :=
  Plane.first_of_storage storage

end StatePeaks.Proof.PlanarProof
