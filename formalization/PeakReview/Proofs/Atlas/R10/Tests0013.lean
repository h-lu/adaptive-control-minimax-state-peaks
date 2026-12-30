module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R10.Data0013

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R10

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case42llllll : EmptyBox (config 10 42) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) 29 65520) 4 4962) := by
  apply EmptyBox.test case42llllllData
  decide +kernel

theorem case42lllllr : EmptyBox (config 10 42) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) 29 65520) 4 4962) := by
  apply EmptyBox.test case42lllllrData
  decide +kernel

theorem case42llllr : EmptyBox (config 10 42) (setLo (setHi (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) 29 65520) := by
  apply EmptyBox.test case42llllrData
  decide +kernel

theorem case42lllr : EmptyBox (config 10 42) (setLo (setHi (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) 5 9191) := by
  apply EmptyBox.test case42lllrData
  decide +kernel

theorem case42llr : EmptyBox (config 10 42) (setLo (setHi (setHi (seed (config 10 42)) 4 17250) 5 15846) 4 10005) := by
  apply EmptyBox.test case42llrData
  decide +kernel

theorem case42lr : EmptyBox (config 10 42) (setLo (setHi (seed (config 10 42)) 4 17250) 5 15846) := by
  apply EmptyBox.test case42lrData
  decide +kernel

theorem case42r : EmptyBox (config 10 42) (setLo (seed (config 10 42)) 4 17250) := by
  apply EmptyBox.test case42rData
  decide +kernel

theorem case48lll : EmptyBox (config 10 48) (setHi (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) := by
  apply EmptyBox.test case48lllData
  decide +kernel

theorem case48llrlllll : EmptyBox (config 10 48) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) 4 6393) 2 9503) := by
  apply EmptyBox.test case48llrlllllData
  decide +kernel

theorem case48llrllllr : EmptyBox (config 10 48) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) 4 6393) 2 9503) := by
  apply EmptyBox.test case48llrllllrData
  decide +kernel

theorem case48llrlllr : EmptyBox (config 10 48) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) 4 6393) := by
  apply EmptyBox.test case48llrlllrData
  decide +kernel

theorem case48llrllr : EmptyBox (config 10 48) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 20 14060) := by
  apply EmptyBox.test case48llrllrData
  decide +kernel

theorem case48llrlr : EmptyBox (config 10 48) (setLo (setHi (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) := by
  apply EmptyBox.test case48llrlrData
  decide +kernel

theorem case48llrr : EmptyBox (config 10 48) (setLo (setLo (setHi (setHi (seed (config 10 48)) 4 19005) 5 17525) 29 48790) 4 11023) := by
  apply EmptyBox.test case48llrrData
  decide +kernel

theorem case48lr : EmptyBox (config 10 48) (setLo (setHi (seed (config 10 48)) 4 19005) 5 17525) := by
  apply EmptyBox.test case48lrData
  decide +kernel

theorem case48r : EmptyBox (config 10 48) (setLo (seed (config 10 48)) 4 19005) := by
  apply EmptyBox.test case48rData
  decide +kernel

theorem case56llllllllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) := by
  apply EmptyBox.test case56llllllllllData
  decide +kernel

theorem case56lllllllllrlll : EmptyBox (config 10 56) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 2 12835) := by
  apply EmptyBox.test case56lllllllllrlllData
  decide +kernel

theorem case56lllllllllrllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 2 12835) := by
  apply EmptyBox.test case56lllllllllrllrData
  decide +kernel

theorem case56lllllllllrlrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) := by
  apply EmptyBox.test case56lllllllllrlrlData
  decide +kernel

theorem case56lllllllllrlrrl : EmptyBox (config 10 56) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) := by
  apply EmptyBox.test case56lllllllllrlrrlData
  decide +kernel

theorem case56lllllllllrlrrrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) 5 3653) := by
  apply EmptyBox.test case56lllllllllrlrrrllData
  decide +kernel

theorem case56lllllllllrlrrrlrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) 5 3653) 4 9078) := by
  apply EmptyBox.test case56lllllllllrlrrrlrlData
  decide +kernel

theorem case56lllllllllrlrrrlrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) 5 3653) 4 9078) := by
  apply EmptyBox.test case56lllllllllrlrrrlrrData
  decide +kernel

theorem case56lllllllllrlrrrr : EmptyBox (config 10 56) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) 4 6393) 29 49314) 3 8148) 29 72496) := by
  apply EmptyBox.test case56lllllllllrlrrrrData
  decide +kernel

theorem case56lllllllllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) 2 7933) 20 4832) := by
  apply EmptyBox.test case56lllllllllrrData
  decide +kernel

theorem case56llllllllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) 5 6742) := by
  apply EmptyBox.test case56llllllllrData
  decide +kernel

theorem case56lllllllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) 20 6734) := by
  apply EmptyBox.test case56lllllllrData
  decide +kernel

theorem case56llllllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 84283) := by
  apply EmptyBox.test case56llllllrData
  decide +kernel

theorem case56lllllrllll : EmptyBox (config 10 56) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) := by
  apply EmptyBox.test case56lllllrllllData
  decide +kernel

theorem case56lllllrlllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) := by
  apply EmptyBox.test case56lllllrlllrlData
  decide +kernel

theorem case56lllllrlllrrlll : EmptyBox (config 10 56) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) := by
  apply EmptyBox.test case56lllllrlllrrlllData
  decide +kernel

theorem case56lllllrlllrrllrll : EmptyBox (config 10 56) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) 29 72265) 3 11859) := by
  apply EmptyBox.test case56lllllrlllrrllrllData
  decide +kernel

theorem case56lllllrlllrrllrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) 29 72265) 3 11859) := by
  apply EmptyBox.test case56lllllrlllrrllrlrData
  decide +kernel

theorem case56lllllrlllrrllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) 29 48164) 29 72265) := by
  apply EmptyBox.test case56lllllrlllrrllrrData
  decide +kernel

theorem case56lllllrlllrrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) 20 5900) := by
  apply EmptyBox.test case56lllllrlllrrlrData
  decide +kernel

theorem case56lllllrlllrrr : EmptyBox (config 10 56) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 3 8383) 2 8225) 4 15653) := by
  apply EmptyBox.test case56lllllrlllrrrData
  decide +kernel

theorem case56lllllrllrl : EmptyBox (config 10 56) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) := by
  apply EmptyBox.test case56lllllrllrlData
  decide +kernel

theorem case56lllllrllrrl : EmptyBox (config 10 56) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) 29 26489) := by
  apply EmptyBox.test case56lllllrllrrlData
  decide +kernel

theorem case56lllllrllrrrl : EmptyBox (config 10 56) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) 29 26489) 2 7640) := by
  apply EmptyBox.test case56lllllrllrrrlData
  decide +kernel

theorem case56lllllrllrrrr : EmptyBox (config 10 56) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) 5 7107) 20 2954) 29 26489) 2 7640) := by
  apply EmptyBox.test case56lllllrllrrrrData
  decide +kernel

theorem case56lllllrlr : EmptyBox (config 10 56) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) 20 8875) := by
  apply EmptyBox.test case56lllllrlrData
  decide +kernel

theorem case56lllllrr : EmptyBox (config 10 56) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) 4 11023) 29 82300) := by
  apply EmptyBox.test case56lllllrrData
  decide +kernel

theorem case56llllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) 5 13483) := by
  apply EmptyBox.test case56llllrData
  decide +kernel

theorem case56lllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 20 11914) := by
  apply EmptyBox.test case56lllrData
  decide +kernel

theorem case56llrlll : EmptyBox (config 10 56) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) := by
  apply EmptyBox.test case56llrlllData
  decide +kernel

theorem case56llrllrlll : EmptyBox (config 10 56) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) 4 26988) 5 7885) := by
  apply EmptyBox.test case56llrllrlllData
  decide +kernel

theorem case56llrllrllr : EmptyBox (config 10 56) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 10 56)) 5 23246) 20 19678) 4 19005) 5 13594) 29 79738) 3 8815) 20 11958) 4 26988) 5 7885) := by
  apply EmptyBox.test case56llrllrllrData
  decide +kernel
