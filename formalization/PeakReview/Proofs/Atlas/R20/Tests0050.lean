module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0050

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) 3 11829) 1 13519) 20 4638) 4 18110) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlllllData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) 3 11829) 1 13519) 20 4638) 4 18110) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrllllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) 3 11829) 1 13519) 20 4638) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) 3 11829) 1 13519) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) 3 11829) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrlrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) 5 9519) 28 48742) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrlrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) 1 4671) 28 20499) 19 7258) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrllrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) 2 17966) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrlrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) 25 16382) 25 18732) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrlrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllllrrrrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) 3 11179) 5 6206) 4 17291) 5 7442) 20 2957) 19 4218) 28 59327) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllllrrrrrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) 19 10098) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 20 6167) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrlllData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) 10 17151) 2 20950) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrrllData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) 10 17151) 2 20950) 20 3679) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrrlrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrrlrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) 10 17151) 2 20950) 20 3679) 5 10104) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrrlrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrrlrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) 10 17151) 2 20950) 20 3679) 5 10104) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrrlrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) 3 11179) 10 8936) 10 17151) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrllrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) 28 60065) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrlrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrlrrrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 2 19274) 5 5812) 20 2679) 19 4601) 5 8834) 20 6471) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrlrrrrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllllllData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) 19 4008) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllllrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllllrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) 19 4008) 19 7783) 5 7211) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllllrrllData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllllrrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) 19 4008) 19 7783) 5 7211) 2 18420) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllllrrlrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllllrrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) 19 4008) 19 7783) 5 7211) 2 18420) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllllrrlrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) 20 2810) 19 4008) 19 7783) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllllrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) 3 15260) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 2 19894) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 20 1939) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 20 1939) 19 3292) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllrrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 20 1939) 19 3292) 2 19360) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllrrrlData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlllrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) 4 17443) 20 1939) 19 3292) 2 19360) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlllrrrrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) 19 10308) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrllrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) 28 70214) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrlrData
  decide +kernel

theorem case41lllrlllllrllrlllrrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) 4 15653) 5 3740) 29 46766) 3 12393) 20 5984) := by
  apply EmptyBox.test case41lllrlllllrllrlllrrrrrData
  decide +kernel

theorem case41lllrlllllrllrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 28 93823) := by
  apply EmptyBox.test case41lllrlllllrllrllrData
  decide +kernel

theorem case41lllrlllllrllrlrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) := by
  apply EmptyBox.test case41lllrlllllrllrlrlllData
  decide +kernel

theorem case41lllrlllllrllrlrllrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrllData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrllData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrlrllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) 19 8857) 4 13172) 20 4297) 2 20305) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrlrllllData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrlrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) 19 8857) 4 13172) 20 4297) 2 20305) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrlrlllrData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrlrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) 19 8857) 4 13172) 20 4297) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrlrllrData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) 19 8857) 4 13172) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrlrlrData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) 5 5455) 19 8857) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrlrrData
  decide +kernel

theorem case41lllrlllllrllrlrllrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) 3 13074) 28 75972) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrlrrData
  decide +kernel

theorem case41lllrlllllrllrlrllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 5 3078) 20 5840) := by
  apply EmptyBox.test case41lllrlllllrllrlrllrrData
  decide +kernel

theorem case41lllrlllllrllrlrlrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 3 14638) 2 19596) := by
  apply EmptyBox.test case41lllrlllllrllrlrlrllData
  decide +kernel

theorem case41lllrlllllrllrlrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 3 14638) 2 19596) := by
  apply EmptyBox.test case41lllrlllllrllrlrlrlrData
  decide +kernel

theorem case41lllrlllllrllrlrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) 4 15530) 3 14638) := by
  apply EmptyBox.test case41lllrlllllrllrlrlrrData
  decide +kernel

theorem case41lllrlllllrllrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) 29 56704) 29 73348) := by
  apply EmptyBox.test case41lllrlllllrllrlrrData
  decide +kernel

theorem case41lllrlllllrllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) 29 39570) 19 15072) := by
  apply EmptyBox.test case41lllrlllllrllrrData
  decide +kernel

theorem case41lllrlllllrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) 11 22964) := by
  apply EmptyBox.test case41lllrlllllrlrData
  decide +kernel

theorem case41lllrlllllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) 4 11023) 29 80365) := by
  apply EmptyBox.test case41lllrlllllrrData
  decide +kernel

theorem case41lllrllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) 10 24618) := by
  apply EmptyBox.test case41lllrllllrData
  decide +kernel

theorem case41lllrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 20 8165) := by
  apply EmptyBox.test case41lllrlllrData
  decide +kernel

theorem case41lllrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) := by
  apply EmptyBox.test case41lllrllrlData
  decide +kernel

theorem case41lllrllrrlllllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 19 9430) 4 7096) := by
  apply EmptyBox.test case41lllrllrrlllllllData
  decide +kernel

theorem case41lllrllrrllllllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 19 9430) 4 7096) 2 20375) := by
  apply EmptyBox.test case41lllrllrrllllllrlData
  decide +kernel

theorem case41lllrllrrllllllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 19 9430) 4 7096) 2 20375) := by
  apply EmptyBox.test case41lllrllrrllllllrrData
  decide +kernel

theorem case41lllrllrrlllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 19 9430) := by
  apply EmptyBox.test case41lllrllrrlllllrData
  decide +kernel

theorem case41lllrllrrllllrllllllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) 5 12774) 29 17433) := by
  apply EmptyBox.test case41lllrllrrllllrllllllllData
  decide +kernel

theorem case41lllrllrrllllrlllllllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) 5 12774) 29 17433) 20 2075) := by
  apply EmptyBox.test case41lllrllrrllllrlllllllrlData
  decide +kernel

theorem case41lllrllrrllllrlllllllrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) 5 12774) 29 17433) 20 2075) 2 18699) := by
  apply EmptyBox.test case41lllrllrrllllrlllllllrrlData
  decide +kernel

theorem case41lllrllrrllllrlllllllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) 5 12774) 29 17433) 20 2075) 2 18699) := by
  apply EmptyBox.test case41lllrllrrllllrlllllllrrrData
  decide +kernel

theorem case41lllrllrrllllrllllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) 5 12774) := by
  apply EmptyBox.test case41lllrllrrllllrllllllrData
  decide +kernel

theorem case41lllrllrrllllrlllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) 20 5951) := by
  apply EmptyBox.test case41lllrllrrllllrlllllrData
  decide +kernel

theorem case41lllrllrrllllrllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 3 13411) := by
  apply EmptyBox.test case41lllrllrrllllrllllrData
  decide +kernel

theorem case41lllrllrrllllrlllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) := by
  apply EmptyBox.test case41lllrllrrllllrlllrlData
  decide +kernel

theorem case41lllrllrrllllrlllrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrlllData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrlData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) 20 6284) 10 18798) 4 14812) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrrlllData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) 20 6284) 10 18798) 4 14812) 28 20951) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrrllrlData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrrllrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) 20 6284) 10 18798) 4 14812) 28 20951) 19 8243) 3 11461) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrrllrrllData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrrllrrlrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) 20 6284) 10 18798) 4 14812) 28 20951) 19 8243) 3 11461) 28 45209) 19 4957) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrrllrrlrllData
  decide +kernel

theorem case41lllrllrrllllrlllrrllrrllrrlrlrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 10965) 5 11023) 4 4894) 29 48790) 28 70822) 19 14184) 11 23708) 4 13078) 4 16067) 5 15191) 19 10206) 2 20375) 19 3368) 28 53081) 3 12879) 29 14900) 20 3210) 20 6284) 10 18798) 4 14812) 28 20951) 19 8243) 3 11461) 28 45209) 19 4957) 5 14052) 5 12405) 29 34543) := by
  apply EmptyBox.test case41lllrllrrllllrlllrrllrrllrrlrlrlllData
  decide +kernel
