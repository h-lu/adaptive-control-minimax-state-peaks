module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R13.Data0004

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R13

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case26rll : EmptyBox (config 13 26) (setHi (setHi (setLo (seed (config 13 26)) 4 19005) 5 13763) 29 48790) := by
  apply EmptyBox.test case26rllData
  decide +kernel

theorem case26rlr : EmptyBox (config 13 26) (setLo (setHi (setLo (seed (config 13 26)) 4 19005) 5 13763) 29 48790) := by
  apply EmptyBox.test case26rlrData
  decide +kernel

theorem case26rr : EmptyBox (config 13 26) (setLo (setLo (seed (config 13 26)) 4 19005) 5 13763) := by
  apply EmptyBox.test case26rrData
  decide +kernel

theorem case32lllllllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) := by
  apply EmptyBox.test case32lllllllllData
  decide +kernel

theorem case32llllllllrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) 3 22880) := by
  apply EmptyBox.test case32llllllllrlllData
  decide +kernel

theorem case32llllllllrllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) 3 22880) 29 28728) := by
  apply EmptyBox.test case32llllllllrllrlData
  decide +kernel

theorem case32llllllllrllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) 3 22880) 29 28728) := by
  apply EmptyBox.test case32llllllllrllrrData
  decide +kernel

theorem case32llllllllrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) 4 1932) := by
  apply EmptyBox.test case32llllllllrlrData
  decide +kernel

theorem case32llllllllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) 5 6393) 20 4905) := by
  apply EmptyBox.test case32llllllllrrData
  decide +kernel

theorem case32lllllllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 4601) := by
  apply EmptyBox.test case32lllllllrData
  decide +kernel

theorem case32llllllrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) := by
  apply EmptyBox.test case32llllllrlllData
  decide +kernel

theorem case32llllllrllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) := by
  apply EmptyBox.test case32llllllrllrlData
  decide +kernel

theorem case32llllllrllrrllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) := by
  apply EmptyBox.test case32llllllrllrrllllData
  decide +kernel

theorem case32llllllrllrrlllrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) 3 28421) := by
  apply EmptyBox.test case32llllllrllrrlllrlData
  decide +kernel

theorem case32llllllrllrrlllrrl : EmptyBox (config 13 32) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) 3 28421) 5 15653) := by
  apply EmptyBox.test case32llllllrllrrlllrrlData
  decide +kernel

theorem case32llllllrllrrlllrrr : EmptyBox (config 13 32) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) 29 26790) 3 28421) 5 15653) := by
  apply EmptyBox.test case32llllllrllrrlllrrrData
  decide +kernel

theorem case32llllllrllrrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) 2 23487) := by
  apply EmptyBox.test case32llllllrllrrllrData
  decide +kernel

theorem case32llllllrllrrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) 28 83812) := by
  apply EmptyBox.test case32llllllrllrrlrData
  decide +kernel

theorem case32llllllrllrrr : EmptyBox (config 13 32) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) 29 21458) 3 22418) 29 32937) := by
  apply EmptyBox.test case32llllllrllrrrData
  decide +kernel

theorem case32llllllrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) 27 16387) := by
  apply EmptyBox.test case32llllllrlrData
  decide +kernel

theorem case32llllllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) 5 11023) 4 3287) := by
  apply EmptyBox.test case32llllllrrData
  decide +kernel

theorem case32lllllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) 4 7827) := by
  apply EmptyBox.test case32lllllrData
  decide +kernel

theorem case32llllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) 29 48790) := by
  apply EmptyBox.test case32llllrData
  decide +kernel

theorem case32lllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) 20 10664) := by
  apply EmptyBox.test case32lllrData
  decide +kernel

theorem case32llr : EmptyBox (config 13 32) (setLo (setHi (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 11897) := by
  apply EmptyBox.test case32llrData
  decide +kernel

theorem case32lrllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) := by
  apply EmptyBox.test case32lrllllData
  decide +kernel

theorem case32lrlllrlllll : EmptyBox (config 13 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) := by
  apply EmptyBox.test case32lrlllrlllllData
  decide +kernel

theorem case32lrlllrllllrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) := by
  apply EmptyBox.test case32lrlllrllllrllData
  decide +kernel

theorem case32lrlllrllllrlrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) := by
  apply EmptyBox.test case32lrlllrllllrlrllData
  decide +kernel

theorem case32lrlllrllllrlrlrl : EmptyBox (config 13 32) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) 1 7576) := by
  apply EmptyBox.test case32lrlllrllllrlrlrlData
  decide +kernel

theorem case32lrlllrllllrlrlrrl : EmptyBox (config 13 32) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) 1 7576) 5 24848) := by
  apply EmptyBox.test case32lrlllrllllrlrlrrlData
  decide +kernel

theorem case32lrlllrllllrlrlrrr : EmptyBox (config 13 32) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 20 4693) 1 7576) 5 24848) := by
  apply EmptyBox.test case32lrlllrllllrlrlrrrData
  decide +kernel

theorem case32lrlllrllllrlrrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) := by
  apply EmptyBox.test case32lrlllrllllrlrrllData
  decide +kernel

theorem case32lrlllrllllrlrrlrll : EmptyBox (config 13 32) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrllData
  decide +kernel

theorem case32lrlllrllllrlrrlrlrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) 20 9106) 3 30266) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrlrlllData
  decide +kernel

theorem case32lrlllrllllrlrrlrlrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) 20 9106) 3 30266) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrlrllrData
  decide +kernel

theorem case32lrlllrllllrlrrlrlrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) 20 9106) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrlrlrData
  decide +kernel

theorem case32lrlllrllllrlrrlrlrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) 2 19044) 5 22394) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrlrrData
  decide +kernel

theorem case32lrlllrllllrlrrlrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) 29 26765) 4 2289) := by
  apply EmptyBox.test case32lrlllrllllrlrrlrrData
  decide +kernel

theorem case32lrlllrllllrlrrr : EmptyBox (config 13 32) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) 29 22407) 3 28454) 5 24848) := by
  apply EmptyBox.test case32lrlllrllllrlrrrData
  decide +kernel

theorem case32lrlllrllllrr : EmptyBox (config 13 32) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) 29 9182) 5 29080) := by
  apply EmptyBox.test case32lrlllrllllrrData
  decide +kernel

theorem case32lrlllrlllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) 2 23411) := by
  apply EmptyBox.test case32lrlllrlllrData
  decide +kernel

theorem case32lrlllrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) 28 58214) := by
  apply EmptyBox.test case32lrlllrllrData
  decide +kernel

theorem case32lrlllrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 4 3946) := by
  apply EmptyBox.test case32lrlllrlrData
  decide +kernel

theorem case32lrlllrrlll : EmptyBox (config 13 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) 5 26693) 3 28454) := by
  apply EmptyBox.test case32lrlllrrlllData
  decide +kernel

theorem case32lrlllrrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) 5 26693) 3 28454) := by
  apply EmptyBox.test case32lrlllrrllrData
  decide +kernel

theorem case32lrlllrrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) 5 26693) := by
  apply EmptyBox.test case32lrlllrrlrData
  decide +kernel

theorem case32lrlllrrr : EmptyBox (config 13 32) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) 3 22496) 29 31983) 29 60666) := by
  apply EmptyBox.test case32lrlllrrrData
  decide +kernel

theorem case32lrllr : EmptyBox (config 13 32) (setLo (setHi (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) 20 13765) := by
  apply EmptyBox.test case32lrllrData
  decide +kernel

theorem case32lrlr : EmptyBox (config 13 32) (setLo (setHi (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) 29 74737) := by
  apply EmptyBox.test case32lrlrData
  decide +kernel

theorem case32lrr : EmptyBox (config 13 32) (setLo (setLo (setHi (seed (config 13 32)) 4 21200) 5 19005) 4 9395) := by
  apply EmptyBox.test case32lrrData
  decide +kernel

theorem case32r : EmptyBox (config 13 32) (setLo (seed (config 13 32)) 4 21200) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case40 : EmptyBox (config 13 40) (seed (config 13 40)) := by
  apply EmptyBox.test case40Data
  decide +kernel

theorem case42 : EmptyBox (config 13 42) (seed (config 13 42)) := by
  apply EmptyBox.test case42Data
  decide +kernel
