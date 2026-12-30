module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0029

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case09llr : EmptyBox (config 12 9) (setLo (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) := by
  apply EmptyBox.test case09llrData
  decide +kernel

theorem case09lr : EmptyBox (config 12 9) (setLo (setHi (seed (config 12 9)) 4 19005) 20 17675) := by
  apply EmptyBox.test case09lrData
  decide +kernel

theorem case09rllllllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) := by
  apply EmptyBox.test case09rllllllllData
  decide +kernel

theorem case09rlllllllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) := by
  apply EmptyBox.test case09rlllllllrlData
  decide +kernel

theorem case09rlllllllrrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) := by
  apply EmptyBox.test case09rlllllllrrlllData
  decide +kernel

theorem case09rlllllllrrllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) 5 5255) := by
  apply EmptyBox.test case09rlllllllrrllrlData
  decide +kernel

theorem case09rlllllllrrllrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) 5 5255) 2 21290) 3 4137) := by
  apply EmptyBox.test case09rlllllllrrllrrllData
  decide +kernel

theorem case09rlllllllrrllrrlrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) 5 5255) 2 21290) 3 4137) 20 8414) := by
  apply EmptyBox.test case09rlllllllrrllrrlrlData
  decide +kernel

theorem case09rlllllllrrllrrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) 5 5255) 2 21290) 3 4137) 20 8414) := by
  apply EmptyBox.test case09rlllllllrrllrrlrrData
  decide +kernel

theorem case09rlllllllrrllrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) 29 22899) 5 5255) 2 21290) := by
  apply EmptyBox.test case09rlllllllrrllrrrData
  decide +kernel

theorem case09rlllllllrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) 3 7133) := by
  apply EmptyBox.test case09rlllllllrrlrData
  decide +kernel

theorem case09rlllllllrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 29 14987) 20 3847) 2 23570) := by
  apply EmptyBox.test case09rlllllllrrrData
  decide +kernel

theorem case09rllllllrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) := by
  apply EmptyBox.test case09rllllllrlllData
  decide +kernel

theorem case09rllllllrllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) := by
  apply EmptyBox.test case09rllllllrllrllData
  decide +kernel

theorem case09rllllllrllrlrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) 2 20004) 20 7651) 20 4653) := by
  apply EmptyBox.test case09rllllllrllrlrlllData
  decide +kernel

theorem case09rllllllrllrlrllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) 2 20004) 20 7651) 20 4653) 3 6752) := by
  apply EmptyBox.test case09rllllllrllrlrllrlData
  decide +kernel

theorem case09rllllllrllrlrllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) 2 20004) 20 7651) 20 4653) 3 6752) := by
  apply EmptyBox.test case09rllllllrllrlrllrrData
  decide +kernel

theorem case09rllllllrllrlrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) 2 20004) 20 7651) := by
  apply EmptyBox.test case09rllllllrllrlrlrData
  decide +kernel

theorem case09rllllllrllrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 3 4755) 2 20004) := by
  apply EmptyBox.test case09rllllllrllrlrrData
  decide +kernel

theorem case09rllllllrllrrlllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) := by
  apply EmptyBox.test case09rllllllrllrrlllllData
  decide +kernel

theorem case09rllllllrllrrllllrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) := by
  apply EmptyBox.test case09rllllllrllrrllllrllllData
  decide +kernel

theorem case09rllllllrllrrllllrlllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) 4 19902) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrllData
  decide +kernel

theorem case09rllllllrllrrllllrlllrlrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) 4 19902) 25 16130) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrlrlData
  decide +kernel

theorem case09rllllllrllrrllllrlllrlrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) 4 19902) 25 16130) 25 16387) 29 48034) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrlrrllData
  decide +kernel

theorem case09rllllllrllrrllllrlllrlrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) 4 19902) 25 16130) 25 16387) 29 48034) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrlrrlrData
  decide +kernel

theorem case09rllllllrllrrllllrlllrlrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) 4 19902) 25 16130) 25 16387) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrlrrrData
  decide +kernel

theorem case09rllllllrllrrllllrlllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 5 7461) 20 5951) := by
  apply EmptyBox.test case09rllllllrllrrllllrlllrrData
  decide +kernel

theorem case09rllllllrllrrllllrllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrllData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrllData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 47941) 29 46989) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrlllData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 47941) 29 46989) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrllrData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 47941) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrlrData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 44910) 29 47559) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrrllData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 44910) 29 47559) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrrlrData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrlrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) 5 6408) 4 19816) 28 44910) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrlrrrData
  decide +kernel

theorem case09rllllllrllrrllllrllrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) 25 15872) 25 16386) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrlrrData
  decide +kernel

theorem case09rllllllrllrrllllrllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) 3 9297) 20 5906) := by
  apply EmptyBox.test case09rllllllrllrrllllrllrrData
  decide +kernel

theorem case09rllllllrllrrllllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) 2 18067) := by
  apply EmptyBox.test case09rllllllrllrrllllrlrData
  decide +kernel

theorem case09rllllllrllrrllllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2993) 4 20778) := by
  apply EmptyBox.test case09rllllllrllrrllllrrData
  decide +kernel

theorem case09rllllllrllrrlllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) := by
  apply EmptyBox.test case09rllllllrllrrlllrlData
  decide +kernel

theorem case09rllllllrllrrlllrrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) 20 6073) 25 15306) := by
  apply EmptyBox.test case09rllllllrllrrlllrrllllData
  decide +kernel

theorem case09rllllllrllrrlllrrlllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) 20 6073) 25 15306) 25 16386) 2 17904) := by
  apply EmptyBox.test case09rllllllrllrrlllrrlllrllData
  decide +kernel

theorem case09rllllllrllrrlllrrlllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) 20 6073) 25 15306) 25 16386) 2 17904) := by
  apply EmptyBox.test case09rllllllrllrrlllrrlllrlrData
  decide +kernel

theorem case09rllllllrllrrlllrrlllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) 20 6073) 25 15306) 25 16386) := by
  apply EmptyBox.test case09rllllllrllrrlllrrlllrrData
  decide +kernel

theorem case09rllllllrllrrlllrrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) 20 6073) := by
  apply EmptyBox.test case09rllllllrllrrlllrrllrData
  decide +kernel

theorem case09rllllllrllrrlllrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) 4 20628) := by
  apply EmptyBox.test case09rllllllrllrrlllrrlrData
  decide +kernel

theorem case09rllllllrllrrlllrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) 3 10126) 20 2988) 28 48117) := by
  apply EmptyBox.test case09rllllllrllrrlllrrrData
  decide +kernel

theorem case09rllllllrllrrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) 3 12788) := by
  apply EmptyBox.test case09rllllllrllrrllrData
  decide +kernel

theorem case09rllllllrllrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) 20 7440) := by
  apply EmptyBox.test case09rllllllrllrrlrData
  decide +kernel

theorem case09rllllllrllrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) 5 5255) 3 8198) 2 20004) := by
  apply EmptyBox.test case09rllllllrllrrrData
  decide +kernel

theorem case09rllllllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) 29 54179) := by
  apply EmptyBox.test case09rllllllrlrData
  decide +kernel

theorem case09rllllllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) 29 41783) 2 25003) := by
  apply EmptyBox.test case09rllllllrrData
  decide +kernel

theorem case09rlllllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) 4 22869) := by
  apply EmptyBox.test case09rlllllrData
  decide +kernel

theorem case09rllllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 11126) := by
  apply EmptyBox.test case09rllllrData
  decide +kernel

theorem case09rlllrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) := by
  apply EmptyBox.test case09rlllrllllData
  decide +kernel

theorem case09rlllrlllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) := by
  apply EmptyBox.test case09rlllrlllrllData
  decide +kernel

theorem case09rlllrlllrlrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) := by
  apply EmptyBox.test case09rlllrlllrlrlData
  decide +kernel

theorem case09rlllrlllrlrrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) 25 16386) 29 54179) 3 13854) 29 48290) := by
  apply EmptyBox.test case09rlllrlllrlrrllllData
  decide +kernel

theorem case09rlllrlllrlrrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) 25 16386) 29 54179) 3 13854) 29 48290) := by
  apply EmptyBox.test case09rlllrlllrlrrlllrData
  decide +kernel

theorem case09rlllrlllrlrrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) 25 16386) 29 54179) 3 13854) := by
  apply EmptyBox.test case09rlllrlllrlrrllrData
  decide +kernel

theorem case09rlllrlllrlrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) 25 16386) 29 54179) := by
  apply EmptyBox.test case09rlllrlllrlrrlrData
  decide +kernel

theorem case09rlllrlllrlrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) 3 8530) 25 15443) 25 16386) := by
  apply EmptyBox.test case09rlllrlllrlrrrData
  decide +kernel

theorem case09rlllrlllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) 29 41783) 5 10217) := by
  apply EmptyBox.test case09rlllrlllrrData
  decide +kernel

theorem case09rlllrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) 2 24475) := by
  apply EmptyBox.test case09rlllrllrData
  decide +kernel

theorem case09rlllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) 4 20161) := by
  apply EmptyBox.test case09rlllrlrData
  decide +kernel

theorem case09rlllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) 5 9061) 20 9230) := by
  apply EmptyBox.test case09rlllrrData
  decide +kernel

theorem case09rllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) 29 71298) := by
  apply EmptyBox.test case09rllrData
  decide +kernel

theorem case09rlr : EmptyBox (config 12 9) (setLo (setHi (setLo (seed (config 12 9)) 4 19005) 5 17614) 1 25192) := by
  apply EmptyBox.test case09rlrData
  decide +kernel

theorem case09rr : EmptyBox (config 12 9) (setLo (setLo (seed (config 12 9)) 4 19005) 5 17614) := by
  apply EmptyBox.test case09rrData
  decide +kernel

theorem case16llllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) := by
  apply EmptyBox.test case16llllllllData
  decide +kernel

theorem case16lllllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) := by
  apply EmptyBox.test case16lllllllrlData
  decide +kernel

theorem case16lllllllrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 16)) 4 19005) 20 20133) 29 48790) 2 9503) 5 19005) 4 11023) 5 8827) 4 6393) 5 3355) 3 25161) 28 92353) 2 5512) := by
  apply EmptyBox.test case16lllllllrrlllData
  decide +kernel
