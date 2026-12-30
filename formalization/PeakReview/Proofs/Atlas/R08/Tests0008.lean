module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0008

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case07llrlr : EmptyBox (config 8 7) (setLo (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) := by
  apply EmptyBox.test case07llrlrData
  decide +kernel

theorem case07llrrllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) 20 13845) 5 25201) := by
  apply EmptyBox.test case07llrrllllData
  decide +kernel

theorem case07llrrlllr : EmptyBox (config 8 7) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) 20 13845) 5 25201) := by
  apply EmptyBox.test case07llrrlllrData
  decide +kernel

theorem case07llrrllr : EmptyBox (config 8 7) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) 20 13845) := by
  apply EmptyBox.test case07llrrllrData
  decide +kernel

theorem case07llrrlr : EmptyBox (config 8 7) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) := by
  apply EmptyBox.test case07llrrlrData
  decide +kernel

theorem case07llrrr : EmptyBox (config 8 7) (setLo (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) := by
  apply EmptyBox.test case07llrrrData
  decide +kernel

theorem case07lr : EmptyBox (config 8 7) (setLo (setHi (seed (config 8 7)) 20 19832) 29 73733) := by
  apply EmptyBox.test case07lrData
  decide +kernel

theorem case07r : EmptyBox (config 8 7) (setLo (seed (config 8 7)) 20 19832) := by
  apply EmptyBox.test case07rData
  decide +kernel

theorem case11lllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 63507) 4 6393) := by
  apply EmptyBox.test case11lllllllData
  decide +kernel

theorem case11llllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 63507) 4 6393) := by
  apply EmptyBox.test case11llllllrData
  decide +kernel

theorem case11lllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 63507) := by
  apply EmptyBox.test case11lllllrData
  decide +kernel

theorem case11llllrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) := by
  apply EmptyBox.test case11llllrllllData
  decide +kernel

theorem case11llllrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) 4 3252) := by
  apply EmptyBox.test case11llllrlllrlData
  decide +kernel

theorem case11llllrlllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) 4 3252) 3 12961) := by
  apply EmptyBox.test case11llllrlllrrlData
  decide +kernel

theorem case11llllrlllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) 4 3252) 3 12961) := by
  apply EmptyBox.test case11llllrlllrrrData
  decide +kernel

theorem case11llllrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) := by
  apply EmptyBox.test case11llllrllrData
  decide +kernel

theorem case11llllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) := by
  apply EmptyBox.test case11llllrlrData
  decide +kernel

theorem case11llllrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 20 4815) 5 6393) := by
  apply EmptyBox.test case11llllrrlllData
  decide +kernel

theorem case11llllrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 20 4815) 5 6393) := by
  apply EmptyBox.test case11llllrrllrData
  decide +kernel

theorem case11llllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 20 4815) := by
  apply EmptyBox.test case11llllrrlrData
  decide +kernel

theorem case11llllrrrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 5 6393) := by
  apply EmptyBox.test case11llllrrrllllData
  decide +kernel

theorem case11llllrrrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 5 6393) 29 46435) := by
  apply EmptyBox.test case11llllrrrlllrlData
  decide +kernel

theorem case11llllrrrlllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 5 6393) 29 46435) := by
  apply EmptyBox.test case11llllrrrlllrrData
  decide +kernel

theorem case11llllrrrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) := by
  apply EmptyBox.test case11llllrrrllrlData
  decide +kernel

theorem case11llllrrrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) 5 6393) := by
  apply EmptyBox.test case11llllrrrllrrlData
  decide +kernel

theorem case11llllrrrllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) 5 6393) 29 59417) := by
  apply EmptyBox.test case11llllrrrllrrrlData
  decide +kernel

theorem case11llllrrrllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) 5 6393) 29 59417) := by
  apply EmptyBox.test case11llllrrrllrrrrData
  decide +kernel

theorem case11llllrrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) := by
  apply EmptyBox.test case11llllrrrlrData
  decide +kernel

theorem case11llllrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) := by
  apply EmptyBox.test case11llllrrrrData
  decide +kernel

theorem case11lllrlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) := by
  apply EmptyBox.test case11lllrlllllData
  decide +kernel

theorem case11lllrllllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) := by
  apply EmptyBox.test case11lllrllllrllData
  decide +kernel

theorem case11lllrllllrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) 20 6270) 2 19274) := by
  apply EmptyBox.test case11lllrllllrlrllData
  decide +kernel

theorem case11lllrllllrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) 20 6270) 2 19274) := by
  apply EmptyBox.test case11lllrllllrlrlrData
  decide +kernel

theorem case11lllrllllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) 20 6270) := by
  apply EmptyBox.test case11lllrllllrlrrData
  decide +kernel

theorem case11lllrllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) := by
  apply EmptyBox.test case11lllrllllrrData
  decide +kernel

theorem case11lllrlllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) := by
  apply EmptyBox.test case11lllrlllrllData
  decide +kernel

theorem case11lllrlllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) 5 6393) := by
  apply EmptyBox.test case11lllrlllrlrlData
  decide +kernel

theorem case11lllrlllrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) 5 6393) 29 32732) := by
  apply EmptyBox.test case11lllrlllrlrrlData
  decide +kernel

theorem case11lllrlllrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) 5 6393) 29 32732) := by
  apply EmptyBox.test case11lllrlllrlrrrData
  decide +kernel

theorem case11lllrlllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) := by
  apply EmptyBox.test case11lllrlllrrData
  decide +kernel

theorem case11lllrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) := by
  apply EmptyBox.test case11lllrllrlData
  decide +kernel

theorem case11lllrllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) 5 6393) := by
  apply EmptyBox.test case11lllrllrrllData
  decide +kernel

theorem case11lllrllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) 5 6393) 4 15230) := by
  apply EmptyBox.test case11lllrllrrlrlData
  decide +kernel

theorem case11lllrllrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) 5 6393) 4 15230) := by
  apply EmptyBox.test case11lllrllrrlrrData
  decide +kernel

theorem case11lllrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) := by
  apply EmptyBox.test case11lllrllrrrData
  decide +kernel

theorem case11lllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) := by
  apply EmptyBox.test case11lllrlrData
  decide +kernel

theorem case11lllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) := by
  apply EmptyBox.test case11lllrrData
  decide +kernel

theorem case11llrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) := by
  apply EmptyBox.test case11llrllData
  decide +kernel

theorem case11llrlrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) := by
  apply EmptyBox.test case11llrlrllllData
  decide +kernel

theorem case11llrlrlllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) := by
  apply EmptyBox.test case11llrlrlllrlllData
  decide +kernel

theorem case11llrlrlllrllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) := by
  apply EmptyBox.test case11llrlrlllrllrllData
  decide +kernel

theorem case11llrlrlllrllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) 20 2943) := by
  apply EmptyBox.test case11llrlrlllrllrlrlData
  decide +kernel
