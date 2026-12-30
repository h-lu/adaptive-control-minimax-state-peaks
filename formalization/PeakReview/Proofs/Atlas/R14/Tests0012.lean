module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R14.Data0012

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case60llllrr : EmptyBox (config 14 60) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) := by
  apply EmptyBox.test case60llllrrData
  decide +kernel

theorem case60lllr : EmptyBox (config 14 60) (setLo (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) := by
  apply EmptyBox.test case60lllrData
  decide +kernel

theorem case60llr : EmptyBox (config 14 60) (setLo (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) := by
  apply EmptyBox.test case60llrData
  decide +kernel

theorem case60lrll : EmptyBox (config 14 60) (setHi (setHi (setLo (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case60lrllData
  decide +kernel

theorem case60lrlr : EmptyBox (config 14 60) (setLo (setHi (setLo (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case60lrlrData
  decide +kernel

theorem case60lrr : EmptyBox (config 14 60) (setLo (setLo (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) := by
  apply EmptyBox.test case60lrrData
  decide +kernel

theorem case60r : EmptyBox (config 14 60) (setLo (seed (config 14 60)) 5 15473) := by
  apply EmptyBox.test case60rData
  decide +kernel
