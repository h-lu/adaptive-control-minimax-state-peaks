module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R18.Data0032

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R18

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case58lrllrrlrlllrrlrrlr : EmptyBox (config 18 58) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) 29 67256) 5 14375) 20 5350) 4 30340) 3 12020) 2 5248) 3 4348) 20 11658) 3 8798) := by
  apply EmptyBox.test case58lrllrrlrlllrrlrrlrData
  decide +kernel

theorem case58lrllrrlrlllrrlrrr : EmptyBox (config 18 58) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) 29 67256) 5 14375) 20 5350) 4 30340) 3 12020) 2 5248) 3 4348) 20 11658) := by
  apply EmptyBox.test case58lrllrrlrlllrrlrrrData
  decide +kernel

theorem case58lrllrrlrlllrrr : EmptyBox (config 18 58) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) 29 67256) 5 14375) 20 5350) 4 30340) 3 12020) := by
  apply EmptyBox.test case58lrllrrlrlllrrrData
  decide +kernel

theorem case58lrllrrlrllr : EmptyBox (config 18 58) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) 29 67256) 5 14375) := by
  apply EmptyBox.test case58lrllrrlrllrData
  decide +kernel

theorem case58lrllrrlrlr : EmptyBox (config 18 58) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) 29 67256) := by
  apply EmptyBox.test case58lrllrrlrlrData
  decide +kernel

theorem case58lrllrrlrr : EmptyBox (config 18 58) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) 4 26988) 2 11009) := by
  apply EmptyBox.test case58lrllrrlrrData
  decide +kernel

theorem case58lrllrrr : EmptyBox (config 18 58) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) 5 11023) 29 48790) 29 92756) := by
  apply EmptyBox.test case58lrllrrrData
  decide +kernel

theorem case58lrlr : EmptyBox (config 18 58) (setLo (setHi (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) 20 15304) := by
  apply EmptyBox.test case58lrlrData
  decide +kernel

theorem case58lrr : EmptyBox (config 18 58) (setLo (setLo (setHi (seed (config 18 58)) 20 23286) 4 19005) 5 19005) := by
  apply EmptyBox.test case58lrrData
  decide +kernel

theorem case58r : EmptyBox (config 18 58) (setLo (seed (config 18 58)) 20 23286) := by
  apply EmptyBox.test case58rData
  decide +kernel
