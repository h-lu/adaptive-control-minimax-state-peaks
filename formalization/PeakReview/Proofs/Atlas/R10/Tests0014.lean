module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R10.Data0014

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case56llrllrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) 4 26988) := by
  apply EmptyBox.test case56llrllrlrData
  decide +kernel

theorem case56llrllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) := by
  apply EmptyBox.test case56llrllrrData
  decide +kernel

theorem case56llrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) := by
  apply EmptyBox.test case56llrlrData
  decide +kernel

theorem case56llrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) := by
  apply EmptyBox.test case56llrrData
  decide +kernel

theorem case56lr : EmptyBox (config 10 56) (setLo (setHi (seed (config 10 56)) 5 23246) 20 19678) := by
  apply EmptyBox.test case56lrData
  decide +kernel

theorem case56r : EmptyBox (config 10 56) (setLo (seed (config 10 56)) 5 23246) := by
  apply EmptyBox.test case56rData
  decide +kernel

theorem case58llllll : EmptyBox (config 10 58) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 6506) := by
  apply EmptyBox.test case58llllllData
  decide +kernel

theorem case58lllllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 6506) := by
  apply EmptyBox.test case58lllllrData
  decide +kernel

theorem case58llllrll : EmptyBox (config 10 58) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 8985) 4 15467) := by
  apply EmptyBox.test case58llllrllData
  decide +kernel

theorem case58llllrlr : EmptyBox (config 10 58) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 8985) 4 15467) := by
  apply EmptyBox.test case58llllrlrData
  decide +kernel

theorem case58llllrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 4 11023) 5 8985) := by
  apply EmptyBox.test case58llllrrData
  decide +kernel

theorem case58lllrlll : EmptyBox (config 10 58) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) := by
  apply EmptyBox.test case58lllrlllData
  decide +kernel

theorem case58lllrllrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) := by
  apply EmptyBox.test case58lllrllrlData
  decide +kernel

theorem case58lllrllrrl : EmptyBox (config 10 58) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) 3 8202) := by
  apply EmptyBox.test case58lllrllrrlData
  decide +kernel

theorem case58lllrllrrrl : EmptyBox (config 10 58) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) 3 8202) 5 3996) := by
  apply EmptyBox.test case58lllrllrrrlData
  decide +kernel

theorem case58lllrllrrrr : EmptyBox (config 10 58) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 4 6393) 29 37202) 3 8202) 5 3996) := by
  apply EmptyBox.test case58lllrllrrrrData
  decide +kernel

theorem case58lllrlrlll : EmptyBox (config 10 58) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) 3 7057) := by
  apply EmptyBox.test case58lllrlrlllData
  decide +kernel

theorem case58lllrlrllrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) 3 7057) 20 3812) := by
  apply EmptyBox.test case58lllrlrllrlData
  decide +kernel

theorem case58lllrlrllrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) 3 7057) 20 3812) := by
  apply EmptyBox.test case58lllrlrllrrData
  decide +kernel

theorem case58lllrlrlr : EmptyBox (config 10 58) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) 20 6202) := by
  apply EmptyBox.test case58lllrlrlrData
  decide +kernel

theorem case58lllrlrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) 4 11023) 20 14060) := by
  apply EmptyBox.test case58lllrlrrData
  decide +kernel

theorem case58lllrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 2 6881) 5 7653) := by
  apply EmptyBox.test case58lllrrData
  decide +kernel

theorem case58llrl : EmptyBox (config 10 58) (setHi (setLo (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 4 11023) := by
  apply EmptyBox.test case58llrlData
  decide +kernel

theorem case58llrr : EmptyBox (config 10 58) (setLo (setLo (setHi (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 63400) 4 11023) := by
  apply EmptyBox.test case58llrrData
  decide +kernel

theorem case58lrlllll : EmptyBox (config 10 58) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) 20 14060) 5 5211) := by
  apply EmptyBox.test case58lrlllllData
  decide +kernel

theorem case58lrllllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) 20 14060) 5 5211) := by
  apply EmptyBox.test case58lrllllrData
  decide +kernel

theorem case58lrlllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) 20 14060) := by
  apply EmptyBox.test case58lrlllrData
  decide +kernel

theorem case58lrllr : EmptyBox (config 10 58) (setLo (setHi (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) 4 26988) := by
  apply EmptyBox.test case58lrllrData
  decide +kernel

theorem case58lrlr : EmptyBox (config 10 58) (setLo (setHi (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) 5 8985) := by
  apply EmptyBox.test case58lrlrData
  decide +kernel

theorem case58lrr : EmptyBox (config 10 58) (setLo (setLo (setHi (seed (config 10 58)) 5 15491) 4 19005) 29 62202) := by
  apply EmptyBox.test case58lrrData
  decide +kernel

theorem case58r : EmptyBox (config 10 58) (setLo (seed (config 10 58)) 5 15491) := by
  apply EmptyBox.test case58rData
  decide +kernel
