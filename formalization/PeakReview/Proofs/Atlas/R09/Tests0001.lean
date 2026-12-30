module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R09.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R09

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case56 : EmptyBox (config 9 56) (seed (config 9 56)) := by
  apply EmptyBox.test case56Data
  decide +kernel

theorem case60 : EmptyBox (config 9 60) (seed (config 9 60)) := by
  apply EmptyBox.test case60Data
  decide +kernel
