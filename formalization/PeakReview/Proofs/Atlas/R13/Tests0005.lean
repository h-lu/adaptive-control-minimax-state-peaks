module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R13.Data0005

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R13

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case48 : EmptyBox (config 13 48) (seed (config 13 48)) := by
  apply EmptyBox.test case48Data
  decide +kernel

theorem case56 : EmptyBox (config 13 56) (seed (config 13 56)) := by
  apply EmptyBox.test case56Data
  decide +kernel

theorem case58lll : EmptyBox (config 13 58) (setHi (setHi (setHi (seed (config 13 58)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case58lllData
  decide +kernel

theorem case58llr : EmptyBox (config 13 58) (setLo (setHi (setHi (seed (config 13 58)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case58llrData
  decide +kernel

theorem case58lr : EmptyBox (config 13 58) (setLo (setHi (seed (config 13 58)) 4 19005) 5 13763) := by
  apply EmptyBox.test case58lrData
  decide +kernel

theorem case58r : EmptyBox (config 13 58) (setLo (seed (config 13 58)) 4 19005) := by
  apply EmptyBox.test case58rData
  decide +kernel
