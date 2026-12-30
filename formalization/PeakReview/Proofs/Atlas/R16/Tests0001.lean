module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case01llllrrllllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) 5 21617) := by
  apply EmptyBox.test case01llllrrllllrrData
  decide +kernel

theorem case01llllrrlllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) := by
  apply EmptyBox.test case01llllrrlllrData
  decide +kernel

theorem case01llllrrllrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) 20 12202) 29 28728) := by
  apply EmptyBox.test case01llllrrllrlllData
  decide +kernel

theorem case01llllrrllrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) 20 12202) 29 28728) := by
  apply EmptyBox.test case01llllrrllrllrData
  decide +kernel

theorem case01llllrrllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) 20 12202) := by
  apply EmptyBox.test case01llllrrllrlrData
  decide +kernel

theorem case01llllrrllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) := by
  apply EmptyBox.test case01llllrrllrrData
  decide +kernel

theorem case01llllrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) := by
  apply EmptyBox.test case01llllrrlrData
  decide +kernel

theorem case01llllrrrllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) := by
  apply EmptyBox.test case01llllrrrllllData
  decide +kernel

theorem case01llllrrrlllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) := by
  apply EmptyBox.test case01llllrrrlllrllData
  decide +kernel

theorem case01llllrrrlllrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) 4 6393) := by
  apply EmptyBox.test case01llllrrrlllrlrlData
  decide +kernel

theorem case01llllrrrlllrlrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) 4 6393) 29 28728) := by
  apply EmptyBox.test case01llllrrrlllrlrrlData
  decide +kernel

theorem case01llllrrrlllrlrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) 4 6393) 29 28728) := by
  apply EmptyBox.test case01llllrrrlllrlrrrData
  decide +kernel

theorem case01llllrrrlllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) := by
  apply EmptyBox.test case01llllrrrlllrrData
  decide +kernel

theorem case01llllrrrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) := by
  apply EmptyBox.test case01llllrrrllrData
  decide +kernel

theorem case01llllrrrlrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) := by
  apply EmptyBox.test case01llllrrrlrllData
  decide +kernel

theorem case01llllrrrlrlrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) 19 16509) 4 14375) := by
  apply EmptyBox.test case01llllrrrlrlrlllData
  decide +kernel

theorem case01llllrrrlrlrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) 19 16509) 4 14375) := by
  apply EmptyBox.test case01llllrrrlrlrllrData
  decide +kernel

theorem case01llllrrrlrlrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) 19 16509) := by
  apply EmptyBox.test case01llllrrrlrlrlrData
  decide +kernel

theorem case01llllrrrlrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) := by
  apply EmptyBox.test case01llllrrrlrlrrData
  decide +kernel

theorem case01llllrrrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) := by
  apply EmptyBox.test case01llllrrrlrrData
  decide +kernel

theorem case01llllrrrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 7982) := by
  apply EmptyBox.test case01llllrrrrlData
  decide +kernel

theorem case01llllrrrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 7982) := by
  apply EmptyBox.test case01llllrrrrrData
  decide +kernel

theorem case01lllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) := by
  apply EmptyBox.test case01lllrData
  decide +kernel

theorem case01llrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) := by
  apply EmptyBox.test case01llrlData
  decide +kernel

theorem case01llrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) 20 14876) 4 7982) := by
  apply EmptyBox.test case01llrrllData
  decide +kernel

theorem case01llrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) 20 14876) 4 7982) := by
  apply EmptyBox.test case01llrrlrData
  decide +kernel

theorem case01llrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) 20 14876) := by
  apply EmptyBox.test case01llrrrData
  decide +kernel

theorem case01lrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) := by
  apply EmptyBox.test case01lrllData
  decide +kernel

theorem case01lrlrlllllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) := by
  apply EmptyBox.test case01lrlrlllllllData
  decide +kernel

theorem case01lrlrllllllrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 27354) := by
  apply EmptyBox.test case01lrlrllllllrlllData
  decide +kernel

theorem case01lrlrllllllrllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 27354) 2 20375) := by
  apply EmptyBox.test case01lrlrllllllrllrlData
  decide +kernel

theorem case01lrlrllllllrllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 27354) 2 20375) := by
  apply EmptyBox.test case01lrlrllllllrllrrData
  decide +kernel

theorem case01lrlrllllllrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 28409) := by
  apply EmptyBox.test case01lrlrllllllrlrlData
  decide +kernel

theorem case01lrlrllllllrlrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 28409) 4 28138) := by
  apply EmptyBox.test case01lrlrllllllrlrrlData
  decide +kernel

theorem case01lrlrllllllrlrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 28409) 4 28138) := by
  apply EmptyBox.test case01lrlrllllllrlrrrData
  decide +kernel

theorem case01lrlrllllllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) := by
  apply EmptyBox.test case01lrlrllllllrrData
  decide +kernel

theorem case01lrlrlllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) := by
  apply EmptyBox.test case01lrlrlllllrData
  decide +kernel

theorem case01lrlrllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) := by
  apply EmptyBox.test case01lrlrllllrData
  decide +kernel

theorem case01lrlrlllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) := by
  apply EmptyBox.test case01lrlrlllrData
  decide +kernel

theorem case01lrlrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) := by
  apply EmptyBox.test case01lrlrllrData
  decide +kernel

theorem case01lrlrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 2 23265) := by
  apply EmptyBox.test case01lrlrlrlData
  decide +kernel

theorem case01lrlrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 2 23265) := by
  apply EmptyBox.test case01lrlrlrrData
  decide +kernel

theorem case01lrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) := by
  apply EmptyBox.test case01lrlrrData
  decide +kernel

theorem case01lrr : EmptyBox (config 16 1) (setLo (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) := by
  apply EmptyBox.test case01lrrData
  decide +kernel

theorem case01r : EmptyBox (config 16 1) (setLo (seed (config 16 1)) 20 22212) := by
  apply EmptyBox.test case01rData
  decide +kernel

theorem case03lllllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) 2 20787) := by
  apply EmptyBox.test case03lllllllllData
  decide +kernel

theorem case03llllllllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) 2 20787) 4 7982) := by
  apply EmptyBox.test case03llllllllrlData
  decide +kernel

theorem case03llllllllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) 2 20787) 4 7982) := by
  apply EmptyBox.test case03llllllllrrData
  decide +kernel

theorem case03lllllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) := by
  apply EmptyBox.test case03lllllllrData
  decide +kernel

theorem case03llllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) := by
  apply EmptyBox.test case03llllllrData
  decide +kernel

theorem case03lllllrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) := by
  apply EmptyBox.test case03lllllrlllData
  decide +kernel

theorem case03lllllrllrlllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) 28 65200) 2 28494) := by
  apply EmptyBox.test case03lllllrllrlllllData
  decide +kernel
