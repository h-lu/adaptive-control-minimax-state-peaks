module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0079

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case41rllllrlrrrrrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 29 44085) 20 12972) 5 10382) 4 26965) 20 5745) 5 15383) 3 6289) 1 6881) 29 66380) 4 30064) := by
  apply EmptyBox.test case41rllllrlrrrrrrlrData
  decide +kernel

theorem case41rllllrlrrrrrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 29 44085) 20 12972) 5 10382) 4 26965) 20 5745) 5 15383) 3 6289) 1 6881) 29 66380) := by
  apply EmptyBox.test case41rllllrlrrrrrrrData
  decide +kernel

theorem case41rllllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 29 44085) 20 12972) := by
  apply EmptyBox.test case41rllllrrData
  decide +kernel

theorem case41rlllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) := by
  apply EmptyBox.test case41rlllrllData
  decide +kernel

theorem case41rlllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) := by
  apply EmptyBox.test case41rlllrlrlData
  decide +kernel

theorem case41rlllrlrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) 5 11023) := by
  apply EmptyBox.test case41rlllrlrrlData
  decide +kernel

theorem case41rlllrlrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) 5 11023) 3 9503) := by
  apply EmptyBox.test case41rlllrlrrrlData
  decide +kernel

theorem case41rlllrlrrrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) 5 11023) 3 9503) 4 26402) 29 51515) := by
  apply EmptyBox.test case41rlllrlrrrrllData
  decide +kernel

theorem case41rlllrlrrrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) 5 11023) 3 9503) 4 26402) 29 51515) := by
  apply EmptyBox.test case41rlllrlrrrrlrData
  decide +kernel

theorem case41rlllrlrrrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) 20 3428) 29 29375) 5 11023) 3 9503) 4 26402) := by
  apply EmptyBox.test case41rlllrlrrrrrData
  decide +kernel

theorem case41rlllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) 2 23265) 20 8912) := by
  apply EmptyBox.test case41rlllrrData
  decide +kernel

theorem case41rllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 29 80177) := by
  apply EmptyBox.test case41rllrData
  decide +kernel

theorem case41rlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) := by
  apply EmptyBox.test case41rlrlData
  decide +kernel

theorem case41rlrrlllllllllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 28 64809) 20 10572) 2 20333) := by
  apply EmptyBox.test case41rlrrlllllllllllData
  decide +kernel

theorem case41rlrrllllllllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 28 64809) 20 10572) 2 20333) := by
  apply EmptyBox.test case41rlrrllllllllllrData
  decide +kernel

theorem case41rlrrlllllllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 28 64809) 20 10572) := by
  apply EmptyBox.test case41rlrrlllllllllrData
  decide +kernel

theorem case41rlrrllllllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 28 64809) := by
  apply EmptyBox.test case41rlrrllllllllrData
  decide +kernel

theorem case41rlrrlllllllrllllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) := by
  apply EmptyBox.test case41rlrrlllllllrllllllData
  decide +kernel

theorem case41rlrrlllllllrlllllrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 29 15501) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlllData
  decide +kernel

theorem case41rlrrlllllllrlllllrllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 29 15501) 2 18699) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrllrlData
  decide +kernel

theorem case41rlrrlllllllrlllllrllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 29 15501) 2 18699) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrllrrData
  decide +kernel

theorem case41rlrrlllllllrlllllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 1 6881) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlrlData
  decide +kernel

theorem case41rlrrlllllllrlllllrlrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 1 6881) 4 20950) 3 15095) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlrrllData
  decide +kernel

theorem case41rlrrlllllllrlllllrlrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 1 6881) 4 20950) 3 15095) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlrrlrData
  decide +kernel

theorem case41rlrrlllllllrlllllrlrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 1 6881) 4 20950) 3 15095) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlrrrlData
  decide +kernel

theorem case41rlrrlllllllrlllllrlrrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) 3 14161) 1 6881) 4 20950) 3 15095) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrlrrrrData
  decide +kernel

theorem case41rlrrlllllllrlllllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 20 3222) 19 7721) := by
  apply EmptyBox.test case41rlrrlllllllrlllllrrData
  decide +kernel

theorem case41rlrrlllllllrllllrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 3 14257) 19 12671) 2 18699) := by
  apply EmptyBox.test case41rlrrlllllllrllllrlllData
  decide +kernel

theorem case41rlrrlllllllrllllrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 3 14257) 19 12671) 2 18699) := by
  apply EmptyBox.test case41rlrrlllllllrllllrllrData
  decide +kernel

theorem case41rlrrlllllllrllllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 3 14257) 19 12671) := by
  apply EmptyBox.test case41rlrrlllllllrllllrlrData
  decide +kernel

theorem case41rlrrlllllllrllllrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 3 14257) 1 6881) := by
  apply EmptyBox.test case41rlrrlllllllrllllrrlData
  decide +kernel

theorem case41rlrrlllllllrllllrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 20 5184) 3 14257) 1 6881) := by
  apply EmptyBox.test case41rlrrlllllllrllllrrrData
  decide +kernel

theorem case41rlrrlllllllrlllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 1 9247) := by
  apply EmptyBox.test case41rlrrlllllllrlllrllData
  decide +kernel

theorem case41rlrrlllllllrlllrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 1 9247) 29 28728) 2 17727) := by
  apply EmptyBox.test case41rlrrlllllllrlllrlrllData
  decide +kernel

theorem case41rlrrlllllllrlllrlrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 1 9247) 29 28728) 2 17727) := by
  apply EmptyBox.test case41rlrrlllllllrlllrlrlrData
  decide +kernel

theorem case41rlrrlllllllrlllrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 1 9247) 29 28728) := by
  apply EmptyBox.test case41rlrrlllllllrlllrlrrData
  decide +kernel

theorem case41rlrrlllllllrlllrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrlData
  decide +kernel

theorem case41rlrrlllllllrlllrrrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) 20 3222) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrlllData
  decide +kernel

theorem case41rlrrlllllllrlllrrrllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) 20 3222) 1 5867) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrllrlData
  decide +kernel

theorem case41rlrrlllllllrlllrrrllrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) 20 3222) 1 5867) 1 10284) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrllrrlData
  decide +kernel

theorem case41rlrrlllllllrlllrrrllrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) 20 3222) 1 5867) 1 10284) 3 15132) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrllrrrlData
  decide +kernel

theorem case41rlrrlllllllrlllrrrllrrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) 20 3222) 1 5867) 1 10284) 3 15132) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrllrrrrData
  decide +kernel

theorem case41rlrrlllllllrlllrrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 19 7721) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrlrData
  decide +kernel

theorem case41rlrrlllllllrlllrrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 1 6881) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrrlData
  decide +kernel

theorem case41rlrrlllllllrlllrrrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) 5 20860) 2 18699) 3 14226) 20 5184) 1 6881) := by
  apply EmptyBox.test case41rlrrlllllllrlllrrrrrData
  decide +kernel

theorem case41rlrrlllllllrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 28 71883) := by
  apply EmptyBox.test case41rlrrlllllllrllrData
  decide +kernel

theorem case41rlrrlllllllrlrllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 16 41)) 4 19005) 20 20511) 5 19005) 3 7258) 29 48790) 4 26988) 5 26988) 2 23265) 19 17451) 4 23635) 5 23149) 3 12551) 20 11635) 2 20375) 3 14161) 2 21627) 28 55904) 5 21163) := by
  apply EmptyBox.test case41rlrrlllllllrlrllllData
  decide +kernel
