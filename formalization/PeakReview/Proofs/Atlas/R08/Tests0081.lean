module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0081

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case41lllrllrrlllrrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) 4 4723) 2 24735) 29 80101) 2 28899) 5 14375) 3 10947) 1 7226) 20 5600) 29 46889) := by
  apply EmptyBox.test case41lllrllrrlllrrlrData
  decide +kernel

theorem case41lllrllrrlllrrr : EmptyBox (config 8 41) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) 4 4723) 2 24735) 29 80101) 2 28899) 5 14375) 3 10947) 1 7226) 20 5600) := by
  apply EmptyBox.test case41lllrllrrlllrrrData
  decide +kernel

theorem case41lllrllrrllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) 4 4723) 2 24735) 29 80101) 2 28899) 5 14375) := by
  apply EmptyBox.test case41lllrllrrllrData
  decide +kernel

theorem case41lllrllrrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) 4 4723) 2 24735) 29 80101) 2 28899) := by
  apply EmptyBox.test case41lllrllrrlrData
  decide +kernel

theorem case41lllrllrrr : EmptyBox (config 8 41) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) 4 4723) 2 24735) 29 80101) := by
  apply EmptyBox.test case41lllrllrrrData
  decide +kernel

theorem case41lllrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) 20 7961) := by
  apply EmptyBox.test case41lllrlrData
  decide +kernel

theorem case41lllrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 5 11023) 28 87111) := by
  apply EmptyBox.test case41lllrrData
  decide +kernel

theorem case41llrlllll : EmptyBox (config 8 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 20 8514) 1 9505) 5 9589) := by
  apply EmptyBox.test case41llrlllllData
  decide +kernel

theorem case41llrllllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 20 8514) 1 9505) 5 9589) := by
  apply EmptyBox.test case41llrllllrData
  decide +kernel

theorem case41llrlllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 20 8514) 1 9505) := by
  apply EmptyBox.test case41llrlllrData
  decide +kernel

theorem case41llrllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 20 8514) := by
  apply EmptyBox.test case41llrllrData
  decide +kernel

theorem case41llrlrlllll : EmptyBox (config 8 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 5 4033) := by
  apply EmptyBox.test case41llrlrlllllData
  decide +kernel

theorem case41llrlrllllrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 5 4033) 2 19274) := by
  apply EmptyBox.test case41llrlrllllrlData
  decide +kernel

theorem case41llrlrllllrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 5 4033) 2 19274) := by
  apply EmptyBox.test case41llrlrllllrrData
  decide +kernel

theorem case41llrlrlllrlll : EmptyBox (config 8 41) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 4 14532) := by
  apply EmptyBox.test case41llrlrlllrlllData
  decide +kernel

theorem case41llrlrlllrllrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 4 14532) 3 12393) := by
  apply EmptyBox.test case41llrlrlllrllrlData
  decide +kernel

theorem case41llrlrlllrllrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 4 14532) 3 12393) := by
  apply EmptyBox.test case41llrlrlllrllrrData
  decide +kernel

theorem case41llrlrlllrlrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 3 12393) := by
  apply EmptyBox.test case41llrlrlllrlrlData
  decide +kernel

theorem case41llrlrlllrlrrll : EmptyBox (config 8 41) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 3 12393) 28 89640) 4 14451) := by
  apply EmptyBox.test case41llrlrlllrlrrllData
  decide +kernel

theorem case41llrlrlllrlrrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 3 12393) 28 89640) 4 14451) := by
  apply EmptyBox.test case41llrlrlllrlrrlrData
  decide +kernel

theorem case41llrlrlllrlrrr : EmptyBox (config 8 41) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) 2 19863) 3 12393) 28 89640) := by
  apply EmptyBox.test case41llrlrlllrlrrrData
  decide +kernel

theorem case41llrlrlllrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 34650) 29 54153) := by
  apply EmptyBox.test case41llrlrlllrrData
  decide +kernel

theorem case41llrlrllrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 42902) := by
  apply EmptyBox.test case41llrlrllrlData
  decide +kernel

theorem case41llrlrllrrl : EmptyBox (config 8 41) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 42902) 20 3713) := by
  apply EmptyBox.test case41llrlrllrrlData
  decide +kernel

theorem case41llrlrllrrr : EmptyBox (config 8 41) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) 2 23265) 29 42902) 20 3713) := by
  apply EmptyBox.test case41llrlrllrrrData
  decide +kernel

theorem case41llrlrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 8133) := by
  apply EmptyBox.test case41llrlrlrData
  decide +kernel

theorem case41llrlrrllllllll : EmptyBox (config 8 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 5 13006) := by
  apply EmptyBox.test case41llrlrrllllllllData
  decide +kernel

theorem case41llrlrrlllllllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 5 13006) := by
  apply EmptyBox.test case41llrlrrlllllllrData
  decide +kernel

theorem case41llrlrrllllllrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) := by
  apply EmptyBox.test case41llrlrrllllllrlData
  decide +kernel

theorem case41llrlrrllllllrrlll : EmptyBox (config 8 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 20 5343) 2 22208) := by
  apply EmptyBox.test case41llrlrrllllllrrlllData
  decide +kernel

theorem case41llrlrrllllllrrllr : EmptyBox (config 8 41) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 20 5343) 2 22208) := by
  apply EmptyBox.test case41llrlrrllllllrrllrData
  decide +kernel

theorem case41llrlrrllllllrrlr : EmptyBox (config 8 41) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 20 5343) := by
  apply EmptyBox.test case41llrlrrllllllrrlrData
  decide +kernel

theorem case41llrlrrllllllrrrll : EmptyBox (config 8 41) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) 1 8238) := by
  apply EmptyBox.test case41llrlrrllllllrrrllData
  decide +kernel

theorem case41llrlrrllllllrrrlrll : EmptyBox (config 8 41) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) 1 8238) 20 5798) 2 22367) := by
  apply EmptyBox.test case41llrlrrllllllrrrlrllData
  decide +kernel

theorem case41llrlrrllllllrrrlrlrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) 1 8238) 20 5798) 2 22367) 4 12982) := by
  apply EmptyBox.test case41llrlrrllllllrrrlrlrlData
  decide +kernel

theorem case41llrlrrllllllrrrlrlrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) 1 8238) 20 5798) 2 22367) 4 12982) := by
  apply EmptyBox.test case41llrlrrllllllrrrlrlrrData
  decide +kernel

theorem case41llrlrrllllllrrrlrr : EmptyBox (config 8 41) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) 1 8238) 20 5798) := by
  apply EmptyBox.test case41llrlrrllllllrrrlrrData
  decide +kernel

theorem case41llrlrrllllllrrrr : EmptyBox (config 8 41) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20682) 3 13312) 5 13189) 28 61342) := by
  apply EmptyBox.test case41llrlrrllllllrrrrData
  decide +kernel

theorem case41llrlrrlllllrllll : EmptyBox (config 8 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20124) 3 12445) 20 7189) 29 27471) := by
  apply EmptyBox.test case41llrlrrlllllrllllData
  decide +kernel

theorem case41llrlrrlllllrlllrl : EmptyBox (config 8 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 41)) 4 19005) 5 19005) 4 11023) 29 81085) 3 9503) 5 11023) 20 10353) 2 23795) 5 15588) 29 46623) 28 86986) 4 14759) 2 20124) 3 12445) 20 7189) 29 27471) 29 35515) := by
  apply EmptyBox.test case41llrlrrlllllrlllrlData
  decide +kernel
