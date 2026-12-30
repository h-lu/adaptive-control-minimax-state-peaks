module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0009

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11llrlrlllrllrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) 20 2943) 5 14375) := by
  apply EmptyBox.test case11llrlrlllrllrlrrlData
  decide +kernel

theorem case11llrlrlllrllrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) 20 2943) 5 14375) := by
  apply EmptyBox.test case11llrlrlllrllrlrrrData
  decide +kernel

theorem case11llrlrlllrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) := by
  apply EmptyBox.test case11llrlrlllrllrrData
  decide +kernel

theorem case11llrlrlllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) := by
  apply EmptyBox.test case11llrlrlllrlrData
  decide +kernel

theorem case11llrlrlllrrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) 2 20512) := by
  apply EmptyBox.test case11llrlrlllrrllllData
  decide +kernel

theorem case11llrlrlllrrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) 2 20512) 2 22017) := by
  apply EmptyBox.test case11llrlrlllrrlllrlData
  decide +kernel

theorem case11llrlrlllrrlllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) 2 20512) 2 22017) := by
  apply EmptyBox.test case11llrlrlllrrlllrrData
  decide +kernel

theorem case11llrlrlllrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) := by
  apply EmptyBox.test case11llrlrlllrrllrData
  decide +kernel

theorem case11llrlrlllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) := by
  apply EmptyBox.test case11llrlrlllrrlrData
  decide +kernel

theorem case11llrlrlllrrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) := by
  apply EmptyBox.test case11llrlrlllrrrlllData
  decide +kernel

theorem case11llrlrlllrrrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) := by
  apply EmptyBox.test case11llrlrlllrrrllrlData
  decide +kernel

theorem case11llrlrlllrrrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) 2 21464) := by
  apply EmptyBox.test case11llrlrlllrrrllrrlData
  decide +kernel

theorem case11llrlrlllrrrllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) 2 21464) 20 3074) := by
  apply EmptyBox.test case11llrlrlllrrrllrrrlData
  decide +kernel

theorem case11llrlrlllrrrllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) 2 21464) 20 3074) := by
  apply EmptyBox.test case11llrlrlllrrrllrrrrData
  decide +kernel

theorem case11llrlrlllrrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) := by
  apply EmptyBox.test case11llrlrlllrrrlrlData
  decide +kernel

theorem case11llrlrlllrrrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) := by
  apply EmptyBox.test case11llrlrlllrrrlrrlData
  decide +kernel

theorem case11llrlrlllrrrlrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) 29 37154) := by
  apply EmptyBox.test case11llrlrlllrrrlrrrlData
  decide +kernel

theorem case11llrlrlllrrrlrrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) 29 37154) 2 22062) := by
  apply EmptyBox.test case11llrlrlllrrrlrrrrlData
  decide +kernel

theorem case11llrlrlllrrrlrrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) 29 37154) 2 22062) := by
  apply EmptyBox.test case11llrlrlllrrrlrrrrrData
  decide +kernel

theorem case11llrlrlllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) := by
  apply EmptyBox.test case11llrlrlllrrrrData
  decide +kernel

theorem case11llrlrllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) := by
  apply EmptyBox.test case11llrlrllrllData
  decide +kernel

theorem case11llrlrllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) 3 10490) := by
  apply EmptyBox.test case11llrlrllrlrlData
  decide +kernel

theorem case11llrlrllrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) 3 10490) 2 27394) := by
  apply EmptyBox.test case11llrlrllrlrrlData
  decide +kernel

theorem case11llrlrllrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) 3 10490) 2 27394) := by
  apply EmptyBox.test case11llrlrllrlrrrData
  decide +kernel

theorem case11llrlrllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) := by
  apply EmptyBox.test case11llrlrllrrllData
  decide +kernel

theorem case11llrlrllrrlrllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) 20 6449) 5 13563) := by
  apply EmptyBox.test case11llrlrllrrlrllllllData
  decide +kernel

theorem case11llrlrllrrlrlllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) 20 6449) 5 13563) := by
  apply EmptyBox.test case11llrlrllrrlrlllllrData
  decide +kernel

theorem case11llrlrllrrlrllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) 20 6449) := by
  apply EmptyBox.test case11llrlrllrrlrllllrData
  decide +kernel

theorem case11llrlrllrrlrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) := by
  apply EmptyBox.test case11llrlrllrrlrlllrData
  decide +kernel

theorem case11llrlrllrrlrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 28 55592) := by
  apply EmptyBox.test case11llrlrllrrlrllrlData
  decide +kernel

theorem case11llrlrllrrlrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 28 55592) := by
  apply EmptyBox.test case11llrlrllrrlrllrrData
  decide +kernel

theorem case11llrlrllrrlrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) := by
  apply EmptyBox.test case11llrlrllrrlrlrlData
  decide +kernel

theorem case11llrlrllrrlrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) := by
  apply EmptyBox.test case11llrlrllrrlrlrrlData
  decide +kernel

theorem case11llrlrllrrlrlrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) 5 15653) := by
  apply EmptyBox.test case11llrlrllrrlrlrrrlData
  decide +kernel

theorem case11llrlrllrrlrlrrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) 5 15653) 1 21785) := by
  apply EmptyBox.test case11llrlrllrrlrlrrrrlData
  decide +kernel

theorem case11llrlrllrrlrlrrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) 5 15653) 1 21785) := by
  apply EmptyBox.test case11llrlrllrrlrlrrrrrData
  decide +kernel

theorem case11llrlrllrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) := by
  apply EmptyBox.test case11llrlrllrrlrrData
  decide +kernel

theorem case11llrlrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) := by
  apply EmptyBox.test case11llrlrllrrrData
  decide +kernel

theorem case11llrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) := by
  apply EmptyBox.test case11llrlrlrData
  decide +kernel

theorem case11llrlrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) := by
  apply EmptyBox.test case11llrlrrlllData
  decide +kernel

theorem case11llrlrrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) := by
  apply EmptyBox.test case11llrlrrllrlData
  decide +kernel

theorem case11llrlrrllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) 2 25887) := by
  apply EmptyBox.test case11llrlrrllrrllData
  decide +kernel

theorem case11llrlrrllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) 2 25887) 4 8510) := by
  apply EmptyBox.test case11llrlrrllrrlrlData
  decide +kernel

theorem case11llrlrrllrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) 2 25887) 4 8510) := by
  apply EmptyBox.test case11llrlrrllrrlrrData
  decide +kernel

theorem case11llrlrrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) := by
  apply EmptyBox.test case11llrlrrllrrrData
  decide +kernel

theorem case11llrlrrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) 2 23973) := by
  apply EmptyBox.test case11llrlrrlrllData
  decide +kernel
