module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R22.Data0012

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case56llllrll : EmptyBox (config 22 56) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 2 6881) 5 5780) 4 6393) := by
  apply EmptyBox.test case56llllrllData
  decide +kernel

theorem case56llllrlr : EmptyBox (config 22 56) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 2 6881) 5 5780) 4 6393) := by
  apply EmptyBox.test case56llllrlrData
  decide +kernel

theorem case56llllrr : EmptyBox (config 22 56) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 2 6881) 5 5780) := by
  apply EmptyBox.test case56llllrrData
  decide +kernel

theorem case56lllrll : EmptyBox (config 22 56) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 5 6397) 4 15653) := by
  apply EmptyBox.test case56lllrllData
  decide +kernel

theorem case56lllrlr : EmptyBox (config 22 56) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 5 6397) 4 15653) := by
  apply EmptyBox.test case56lllrlrData
  decide +kernel

theorem case56lllrr : EmptyBox (config 22 56) (setLo (setLo (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 5 6397) := by
  apply EmptyBox.test case56lllrrData
  decide +kernel

theorem case56llrll : EmptyBox (config 22 56) (setHi (setHi (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) 5 7983) := by
  apply EmptyBox.test case56llrllData
  decide +kernel

theorem case56llrlr : EmptyBox (config 22 56) (setLo (setHi (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) 5 7983) := by
  apply EmptyBox.test case56llrlrData
  decide +kernel

theorem case56llrrl : EmptyBox (config 22 56) (setHi (setLo (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) 5 7983) := by
  apply EmptyBox.test case56llrrlData
  decide +kernel

theorem case56llrrr : EmptyBox (config 22 56) (setLo (setLo (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) 5 7983) := by
  apply EmptyBox.test case56llrrrData
  decide +kernel

theorem case56lr : EmptyBox (config 22 56) (setLo (setHi (seed (config 22 56)) 29 48790) 5 13763) := by
  apply EmptyBox.test case56lrData
  decide +kernel

theorem case56rlllll : EmptyBox (config 22 56) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) 5 9999) 4 11023) := by
  apply EmptyBox.test case56rlllllData
  decide +kernel

theorem case56rllllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) 5 9999) 4 11023) := by
  apply EmptyBox.test case56rllllrData
  decide +kernel

theorem case56rlllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) 5 9999) := by
  apply EmptyBox.test case56rlllrData
  decide +kernel

theorem case56rllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) := by
  apply EmptyBox.test case56rllrData
  decide +kernel

theorem case56rlr : EmptyBox (config 22 56) (setLo (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) := by
  apply EmptyBox.test case56rlrData
  decide +kernel

theorem case56rrlll : EmptyBox (config 22 56) (setHi (setHi (setHi (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) 29 76494) 4 26988) := by
  apply EmptyBox.test case56rrlllData
  decide +kernel

theorem case56rrllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) 29 76494) 4 26988) := by
  apply EmptyBox.test case56rrllrData
  decide +kernel

theorem case56rrlr : EmptyBox (config 22 56) (setLo (setHi (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) 29 76494) := by
  apply EmptyBox.test case56rrlrData
  decide +kernel

theorem case56rrr : EmptyBox (config 22 56) (setLo (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) := by
  apply EmptyBox.test case56rrrData
  decide +kernel

theorem case60llllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) 5 5780) 2 6881) := by
  apply EmptyBox.test case60llllllData
  decide +kernel

theorem case60lllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) 5 5780) 2 6881) := by
  apply EmptyBox.test case60lllllrData
  decide +kernel

theorem case60llllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) 5 5780) := by
  apply EmptyBox.test case60llllrData
  decide +kernel

theorem case60lllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case60lllrData
  decide +kernel

theorem case60llr : EmptyBox (config 22 60) (setLo (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) := by
  apply EmptyBox.test case60llrData
  decide +kernel

theorem case60lrll : EmptyBox (config 22 60) (setHi (setHi (setLo (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 15311) 4 26166) := by
  apply EmptyBox.test case60lrllData
  decide +kernel

theorem case60lrlr : EmptyBox (config 22 60) (setLo (setHi (setLo (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 15311) 4 26166) := by
  apply EmptyBox.test case60lrlrData
  decide +kernel

theorem case60lrr : EmptyBox (config 22 60) (setLo (setLo (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 15311) := by
  apply EmptyBox.test case60lrrData
  decide +kernel

theorem case60rllllllllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) := by
  apply EmptyBox.test case60rllllllllllData
  decide +kernel

theorem case60rlllllllllrll : EmptyBox (config 22 60) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) 5 3146) 2 4273) := by
  apply EmptyBox.test case60rlllllllllrllData
  decide +kernel

theorem case60rlllllllllrlr : EmptyBox (config 22 60) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) 5 3146) 2 4273) := by
  apply EmptyBox.test case60rlllllllllrlrData
  decide +kernel

theorem case60rlllllllllrr : EmptyBox (config 22 60) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) 5 3146) := by
  apply EmptyBox.test case60rlllllllllrrData
  decide +kernel

theorem case60rllllllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) := by
  apply EmptyBox.test case60rllllllllrData
  decide +kernel

theorem case60rlllllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) := by
  apply EmptyBox.test case60rlllllllrData
  decide +kernel

theorem case60rllllllrllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) 3 9503) := by
  apply EmptyBox.test case60rllllllrllllData
  decide +kernel

theorem case60rllllllrlllrl : EmptyBox (config 22 60) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) 3 9503) 4 8703) := by
  apply EmptyBox.test case60rllllllrlllrlData
  decide +kernel

theorem case60rllllllrlllrr : EmptyBox (config 22 60) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) 3 9503) 4 8703) := by
  apply EmptyBox.test case60rllllllrlllrrData
  decide +kernel

theorem case60rllllllrllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) := by
  apply EmptyBox.test case60rllllllrllrData
  decide +kernel

theorem case60rllllllrlr : EmptyBox (config 22 60) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) := by
  apply EmptyBox.test case60rllllllrlrData
  decide +kernel

theorem case60rllllllrr : EmptyBox (config 22 60) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) := by
  apply EmptyBox.test case60rllllllrrData
  decide +kernel

theorem case60rlllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) := by
  apply EmptyBox.test case60rlllllrData
  decide +kernel

theorem case60rllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) := by
  apply EmptyBox.test case60rllllrData
  decide +kernel
