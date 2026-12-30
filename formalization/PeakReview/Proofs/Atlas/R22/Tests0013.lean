module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R22.Data0013

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case60rlllrll : EmptyBox (config 22 60) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 20 6202) 5 6774) := by
  apply EmptyBox.test case60rlllrllData
  decide +kernel

theorem case60rlllrlr : EmptyBox (config 22 60) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 20 6202) 5 6774) := by
  apply EmptyBox.test case60rlllrlrData
  decide +kernel

theorem case60rlllrr : EmptyBox (config 22 60) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 20 6202) := by
  apply EmptyBox.test case60rlllrrData
  decide +kernel

theorem case60rllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) := by
  apply EmptyBox.test case60rllrData
  decide +kernel

theorem case60rlr : EmptyBox (config 22 60) (setLo (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) := by
  apply EmptyBox.test case60rlrData
  decide +kernel

theorem case60rrlll : EmptyBox (config 22 60) (setHi (setHi (setHi (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) 29 76494) 4 26988) := by
  apply EmptyBox.test case60rrlllData
  decide +kernel

theorem case60rrllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) 29 76494) 4 26988) := by
  apply EmptyBox.test case60rrllrData
  decide +kernel

theorem case60rrlr : EmptyBox (config 22 60) (setLo (setHi (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) 29 76494) := by
  apply EmptyBox.test case60rrlrData
  decide +kernel

theorem case60rrr : EmptyBox (config 22 60) (setLo (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) := by
  apply EmptyBox.test case60rrrData
  decide +kernel
