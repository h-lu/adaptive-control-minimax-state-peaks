module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0038

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case22rllrllrllrlrlrllrllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 5 25282) 28 65492) 2 14611) 29 11166) 3 20017) 3 18491) := by
  apply EmptyBox.test case22rllrllrllrlrlrllrllrlrData
  decide +kernel

theorem case22rllrllrllrlrlrllrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 5 25282) 28 65492) 2 14611) 29 11166) 3 20017) := by
  apply EmptyBox.test case22rllrllrllrlrlrllrllrrData
  decide +kernel

theorem case22rllrllrllrlrlrllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 5 25282) 28 65492) 2 14611) := by
  apply EmptyBox.test case22rllrllrllrlrlrllrlrData
  decide +kernel

theorem case22rllrllrllrlrlrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 5 25282) 28 65492) := by
  apply EmptyBox.test case22rllrllrllrlrlrllrrData
  decide +kernel

theorem case22rllrllrllrlrlrlrlllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrlllllData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrllData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 20 3612) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrllData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrlrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 20 3612) 3 17543) 1 21847) 4 24543) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrlrlllData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 20 3612) 3 17543) 1 21847) 4 24543) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrlrllrData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 20 3612) 3 17543) 1 21847) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrlrlrData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 20 3612) 3 17543) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrlrrData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 3 17543) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrrlData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrlrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 5 25043) 2 13696) 3 17543) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrlrrrData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 20 4769) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrrlData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 20 4769) 5 25043) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrrrlData
  decide +kernel

theorem case22rllrllrllrlrlrlrllllrrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) 29 20184) 3 18382) 20 4769) 5 25043) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllllrrrrData
  decide +kernel

theorem case22rllrllrllrlrlrlrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) 1 25803) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrlllrData
  decide +kernel

theorem case22rllrllrllrlrlrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) 3 19828) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrllrData
  decide +kernel

theorem case22rllrllrllrlrlrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) 2 14491) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrlrData
  decide +kernel

theorem case22rllrllrllrlrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) 4 23571) 28 63481) := by
  apply EmptyBox.test case22rllrllrllrlrlrlrrData
  decide +kernel

theorem case22rllrllrllrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) 2 13120) 20 10648) := by
  apply EmptyBox.test case22rllrllrllrlrlrrData
  decide +kernel

theorem case22rllrllrllrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) 4 21895) 3 22647) := by
  apply EmptyBox.test case22rllrllrllrlrrData
  decide +kernel

theorem case22rllrllrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 5 23635) 28 90868) := by
  apply EmptyBox.test case22rllrllrllrrData
  decide +kernel

theorem case22rllrllrlrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) := by
  apply EmptyBox.test case22rllrllrlrlData
  decide +kernel

theorem case22rllrllrlrrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) := by
  apply EmptyBox.test case22rllrllrlrrllllData
  decide +kernel

theorem case22rllrllrlrrlllrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) 3 17971) := by
  apply EmptyBox.test case22rllrllrlrrlllrlllData
  decide +kernel

theorem case22rllrllrlrrlllrllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) 3 17971) 2 14342) := by
  apply EmptyBox.test case22rllrllrlrrlllrllrlData
  decide +kernel

theorem case22rllrllrlrrlllrllrrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) 3 17971) 2 14342) 5 28617) 2 15438) := by
  apply EmptyBox.test case22rllrllrlrrlllrllrrllData
  decide +kernel

theorem case22rllrllrlrrlllrllrrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) 3 17971) 2 14342) 5 28617) 2 15438) := by
  apply EmptyBox.test case22rllrllrlrrlllrllrrlrData
  decide +kernel

theorem case22rllrllrlrrlllrllrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) 3 17971) 2 14342) 5 28617) := by
  apply EmptyBox.test case22rllrllrlrrlllrllrrrData
  decide +kernel

theorem case22rllrllrlrrlllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) 3 21732) := by
  apply EmptyBox.test case22rllrllrlrrlllrlrData
  decide +kernel

theorem case22rllrllrlrrlllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 2 11522) 5 30340) := by
  apply EmptyBox.test case22rllrllrlrrlllrrData
  decide +kernel

theorem case22rllrllrlrrllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) := by
  apply EmptyBox.test case22rllrllrlrrllrllData
  decide +kernel

theorem case22rllrllrlrrllrlrlllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) 2 14077) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlllllData
  decide +kernel

theorem case22rllrllrlrrllrlrllllrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) 2 14077) 19 7903) 3 20143) 2 15076) := by
  apply EmptyBox.test case22rllrllrlrrllrlrllllrlllData
  decide +kernel

theorem case22rllrllrlrrllrlrllllrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) 2 14077) 19 7903) 3 20143) 2 15076) := by
  apply EmptyBox.test case22rllrllrlrrllrlrllllrllrData
  decide +kernel

theorem case22rllrllrlrrllrlrllllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) 2 14077) 19 7903) 3 20143) := by
  apply EmptyBox.test case22rllrllrlrrllrlrllllrlrData
  decide +kernel

theorem case22rllrllrlrrllrlrllllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) 2 14077) 19 7903) := by
  apply EmptyBox.test case22rllrllrlrrllrlrllllrrData
  decide +kernel

theorem case22rllrllrlrrllrlrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) 1 25887) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlllrData
  decide +kernel

theorem case22rllrllrlrrllrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 3 22865) := by
  apply EmptyBox.test case22rllrllrlrrllrlrllrData
  decide +kernel

theorem case22rllrllrlrrllrlrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) 3 22640) 29 23553) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrllllData
  decide +kernel

theorem case22rllrllrlrrllrlrlrlllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) 3 22640) 29 23553) 2 12583) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrlllrlData
  decide +kernel

theorem case22rllrllrlrrllrlrlrlllrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) 3 22640) 29 23553) 2 12583) 4 22599) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrlllrrlData
  decide +kernel

theorem case22rllrllrlrrllrlrlrlllrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) 3 22640) 29 23553) 2 12583) 4 22599) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrlllrrrData
  decide +kernel

theorem case22rllrllrlrrllrlrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) 3 22640) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrllrData
  decide +kernel

theorem case22rllrllrlrrllrlrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) 20 12422) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrlrData
  decide +kernel

theorem case22rllrllrlrrllrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 5 28932) 1 25887) := by
  apply EmptyBox.test case22rllrllrlrrllrlrlrrData
  decide +kernel

theorem case22rllrllrlrrllrlrrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrllData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrlllData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrllrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) 3 19816) 1 23810) 2 15046) 3 18375) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrllrllllData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrllrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) 3 19816) 1 23810) 2 15046) 3 18375) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrllrlllrData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrllrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) 3 19816) 1 23810) 2 15046) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrllrllrData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) 3 19816) 1 23810) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrllrlrData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) 5 28466) 3 19816) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrllrrData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) 19 8413) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrlrData
  decide +kernel

theorem case22rllrllrlrrllrlrrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) 2 14077) 28 57928) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrlrrData
  decide +kernel

theorem case22rllrllrlrrllrlrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 10892) 4 23571) 3 22301) := by
  apply EmptyBox.test case22rllrllrlrrllrlrrrData
  decide +kernel

theorem case22rllrllrlrrllrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 11627) := by
  apply EmptyBox.test case22rllrllrlrrllrrlData
  decide +kernel

theorem case22rllrllrlrrllrrrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 22)) 4 19005) 29 79595) 20 19050) 2 8613) 4 25885) 3 25605) 5 19005) 29 34059) 5 26988) 29 20184) 29 26012) 28 80774) 4 21895) 5 30340) 2 11627) 4 23581) 20 13633) 2 14386) := by
  apply EmptyBox.test case22rllrllrlrrllrrrlllData
  decide +kernel
