module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0069

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case41llllrrlllrrlrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 9817) 5 15996) 2 23265) 3 4327) 29 35595) 28 88783) 4 15653) 29 47318) := by
  apply EmptyBox.test case41llllrrlllrrlrrData
  decide +kernel

theorem case41llllrrlllrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 9817) 5 15996) 2 23265) 3 4327) 29 35595) 28 88783) := by
  apply EmptyBox.test case41llllrrlllrrrData
  decide +kernel

theorem case41llllrrllr : EmptyBox (config 12 41) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 9817) 5 15996) 2 23265) := by
  apply EmptyBox.test case41llllrrllrData
  decide +kernel

theorem case41llllrrlr : EmptyBox (config 12 41) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 9817) 5 15996) := by
  apply EmptyBox.test case41llllrrlrData
  decide +kernel

theorem case41llllrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 9817) := by
  apply EmptyBox.test case41llllrrrData
  decide +kernel

theorem case41lllr : EmptyBox (config 12 41) (setLo (setHi (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 29 63507) := by
  apply EmptyBox.test case41lllrData
  decide +kernel

theorem case41llrlllllll : EmptyBox (config 12 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 4 6393) := by
  apply EmptyBox.test case41llrlllllllData
  decide +kernel

theorem case41llrllllllrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 4 6393) 20 4199) 29 34804) := by
  apply EmptyBox.test case41llrllllllrllData
  decide +kernel

theorem case41llrllllllrlrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 4 6393) 20 4199) 29 34804) 29 54397) := by
  apply EmptyBox.test case41llrllllllrlrlData
  decide +kernel

theorem case41llrllllllrlrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 4 6393) 20 4199) 29 34804) 29 54397) := by
  apply EmptyBox.test case41llrllllllrlrrData
  decide +kernel

theorem case41llrllllllrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 4 6393) 20 4199) := by
  apply EmptyBox.test case41llrllllllrrData
  decide +kernel

theorem case41llrlllllrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) := by
  apply EmptyBox.test case41llrlllllrllData
  decide +kernel

theorem case41llrlllllrlrlll : EmptyBox (config 12 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) 20 4713) 29 41308) := by
  apply EmptyBox.test case41llrlllllrlrlllData
  decide +kernel

theorem case41llrlllllrlrllrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) 20 4713) 29 41308) 29 62791) 4 8216) := by
  apply EmptyBox.test case41llrlllllrlrllrllData
  decide +kernel

theorem case41llrlllllrlrllrlr : EmptyBox (config 12 41) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) 20 4713) 29 41308) 29 62791) 4 8216) := by
  apply EmptyBox.test case41llrlllllrlrllrlrData
  decide +kernel

theorem case41llrlllllrlrllrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) 20 4713) 29 41308) 29 62791) := by
  apply EmptyBox.test case41llrlllllrlrllrrData
  decide +kernel

theorem case41llrlllllrlrlr : EmptyBox (config 12 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) 20 4713) := by
  apply EmptyBox.test case41llrlllllrlrlrData
  decide +kernel

theorem case41llrlllllrlrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 4 4339) 5 8588) := by
  apply EmptyBox.test case41llrlllllrlrrData
  decide +kernel

theorem case41llrlllllrrlll : EmptyBox (config 12 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 6393) := by
  apply EmptyBox.test case41llrlllllrrlllData
  decide +kernel

theorem case41llrlllllrrllrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 6393) 4 8699) := by
  apply EmptyBox.test case41llrlllllrrllrlData
  decide +kernel

theorem case41llrlllllrrllrrl : EmptyBox (config 12 41) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 6393) 4 8699) 2 20261) := by
  apply EmptyBox.test case41llrlllllrrllrrlData
  decide +kernel

theorem case41llrlllllrrllrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 6393) 4 8699) 2 20261) := by
  apply EmptyBox.test case41llrlllllrrllrrrData
  decide +kernel

theorem case41llrlllllrrlrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) := by
  apply EmptyBox.test case41llrlllllrrlrlData
  decide +kernel

theorem case41llrlllllrrlrrl : EmptyBox (config 12 41) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) := by
  apply EmptyBox.test case41llrlllllrrlrrlData
  decide +kernel

theorem case41llrlllllrrlrrrl : EmptyBox (config 12 41) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) 29 47673) := by
  apply EmptyBox.test case41llrlllllrrlrrrlData
  decide +kernel

theorem case41llrlllllrrlrrrrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) 29 47673) 29 69263) 4 8234) := by
  apply EmptyBox.test case41llrlllllrrlrrrrllData
  decide +kernel

theorem case41llrlllllrrlrrrrlrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) 29 47673) 29 69263) 4 8234) 5 9592) := by
  apply EmptyBox.test case41llrlllllrrlrrrrlrlData
  decide +kernel

theorem case41llrlllllrrlrrrrlrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) 29 47673) 29 69263) 4 8234) 5 9592) := by
  apply EmptyBox.test case41llrlllllrrlrrrrlrrData
  decide +kernel

theorem case41llrlllllrrlrrrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) 5 8443) 4 4382) 2 20375) 29 47673) 29 69263) := by
  apply EmptyBox.test case41llrlllllrrlrrrrrData
  decide +kernel

theorem case41llrlllllrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) 5 5971) 3 12989) 20 4905) := by
  apply EmptyBox.test case41llrlllllrrrData
  decide +kernel

theorem case41llrllllr : EmptyBox (config 12 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 81453) := by
  apply EmptyBox.test case41llrllllrData
  decide +kernel

theorem case41llrlllrllll : EmptyBox (config 12 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) := by
  apply EmptyBox.test case41llrlllrllllData
  decide +kernel

theorem case41llrlllrlllrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) := by
  apply EmptyBox.test case41llrlllrlllrlData
  decide +kernel

theorem case41llrlllrlllrrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 5 7952) := by
  apply EmptyBox.test case41llrlllrlllrrllData
  decide +kernel

theorem case41llrlllrlllrrlrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 5 7952) 2 19308) := by
  apply EmptyBox.test case41llrlllrlllrrlrlData
  decide +kernel

theorem case41llrlllrlllrrlrr : EmptyBox (config 12 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 5 7952) 2 19308) := by
  apply EmptyBox.test case41llrlllrlllrrlrrData
  decide +kernel

theorem case41llrlllrlllrrrll : EmptyBox (config 12 41) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 2 20541) 5 5942) := by
  apply EmptyBox.test case41llrlllrlllrrrllData
  decide +kernel

theorem case41llrlllrlllrrrlrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 2 20541) 5 5942) 20 1928) := by
  apply EmptyBox.test case41llrlllrlllrrrlrlData
  decide +kernel

theorem case41llrlllrlllrrrlrrl : EmptyBox (config 12 41) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 2 20541) 5 5942) 20 1928) 4 16844) := by
  apply EmptyBox.test case41llrlllrlllrrrlrrlData
  decide +kernel

theorem case41llrlllrlllrrrlrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 2 20541) 5 5942) 20 1928) 4 16844) := by
  apply EmptyBox.test case41llrlllrlllrrrlrrrData
  decide +kernel

theorem case41llrlllrlllrrrr : EmptyBox (config 12 41) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 5 3710) 29 12384) 4 15279) 2 20541) := by
  apply EmptyBox.test case41llrlllrlllrrrrData
  decide +kernel

theorem case41llrlllrllrlll : EmptyBox (config 12 41) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 4 14827) 29 53454) 5 6393) := by
  apply EmptyBox.test case41llrlllrllrlllData
  decide +kernel

theorem case41llrlllrllrllrllll : EmptyBox (config 12 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 4 14827) 29 53454) 5 6393) 3 12393) 5 8757) 4 13003) 29 43982) := by
  apply EmptyBox.test case41llrlllrllrllrllllData
  decide +kernel

theorem case41llrlllrllrllrlllr : EmptyBox (config 12 41) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 4 14827) 29 53454) 5 6393) 3 12393) 5 8757) 4 13003) 29 43982) := by
  apply EmptyBox.test case41llrlllrllrllrlllrData
  decide +kernel

theorem case41llrlllrllrllrllrl : EmptyBox (config 12 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 41)) 5 19005) 4 19005) 3 9503) 2 23265) 20 10645) 5 11023) 4 11023) 29 76037) 20 4768) 29 37101) 4 14827) 29 53454) 5 6393) 3 12393) 5 8757) 4 13003) 29 46586) := by
  apply EmptyBox.test case41llrlllrllrllrllrlData
  decide +kernel
