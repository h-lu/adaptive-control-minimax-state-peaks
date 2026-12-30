module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0056

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case41lllrrlrrrlllrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) 5 11023) 29 48790) 4 4769) 10 24122) 29 76494) 28 49876) 4 13026) 29 60426) 2 27256) := by
  apply EmptyBox.test case41lllrrlrrrlllrlrData
  decide +kernel

theorem case41lllrrlrrrlllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) 5 11023) 29 48790) 4 4769) 10 24122) 29 76494) 28 49876) 4 13026) 29 60426) := by
  apply EmptyBox.test case41lllrrlrrrlllrrData
  decide +kernel

theorem case41lllrrlrrrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) 5 11023) 29 48790) 4 4769) 10 24122) 29 76494) 28 49876) := by
  apply EmptyBox.test case41lllrrlrrrllrData
  decide +kernel

theorem case41lllrrlrrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) 5 11023) 29 48790) 4 4769) 10 24122) 29 76494) := by
  apply EmptyBox.test case41lllrrlrrrlrData
  decide +kernel

theorem case41lllrrlrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) 5 11023) 29 48790) 4 4769) 10 24122) := by
  apply EmptyBox.test case41lllrrlrrrrData
  decide +kernel

theorem case41lllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) 3 9503) 2 23265) 20 12142) := by
  apply EmptyBox.test case41lllrrrData
  decide +kernel

theorem case41llr : EmptyBox (config 20 41) (setLo (setHi (setHi (seed (config 20 41)) 4 19005) 20 16533) 5 19005) := by
  apply EmptyBox.test case41llrData
  decide +kernel

theorem case41lr : EmptyBox (config 20 41) (setLo (setHi (seed (config 20 41)) 4 19005) 20 16533) := by
  apply EmptyBox.test case41lrData
  decide +kernel

theorem case41rllllllllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) := by
  apply EmptyBox.test case41rllllllllllData
  decide +kernel

theorem case41rlllllllllrllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) := by
  apply EmptyBox.test case41rlllllllllrllllData
  decide +kernel

theorem case41rlllllllllrlllrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 5 4057) := by
  apply EmptyBox.test case41rlllllllllrlllrllData
  decide +kernel

theorem case41rlllllllllrlllrlrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 5 4057) 20 9446) 3 4104) := by
  apply EmptyBox.test case41rlllllllllrlllrlrllData
  decide +kernel

theorem case41rlllllllllrlllrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 5 4057) 20 9446) 3 4104) := by
  apply EmptyBox.test case41rlllllllllrlllrlrlrData
  decide +kernel

theorem case41rlllllllllrlllrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 5 4057) 20 9446) := by
  apply EmptyBox.test case41rlllllllllrlllrlrrData
  decide +kernel

theorem case41rlllllllllrlllrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) := by
  apply EmptyBox.test case41rlllllllllrlllrrlData
  decide +kernel

theorem case41rlllllllllrlllrrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) 3 1796) := by
  apply EmptyBox.test case41rlllllllllrlllrrrllData
  decide +kernel

theorem case41rlllllllllrlllrrrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) 3 1796) 3 4858) := by
  apply EmptyBox.test case41rlllllllllrlllrrrlrlData
  decide +kernel

theorem case41rlllllllllrlllrrrlrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) 3 1796) 3 4858) 28 62986) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrlllrrrlrrllData
  decide +kernel

theorem case41rlllllllllrlllrrrlrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) 3 1796) 3 4858) 28 62986) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrlllrrrlrrlrData
  decide +kernel

theorem case41rlllllllllrlllrrrlrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) 3 1796) 3 4858) 28 62986) := by
  apply EmptyBox.test case41rlllllllllrlllrrrlrrrData
  decide +kernel

theorem case41rlllllllllrlllrrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 20 3474) 5 6995) 4 21690) 20 9361) := by
  apply EmptyBox.test case41rlllllllllrlllrrrrData
  decide +kernel

theorem case41rlllllllllrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) := by
  apply EmptyBox.test case41rlllllllllrllrlData
  decide +kernel

theorem case41rlllllllllrllrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) := by
  apply EmptyBox.test case41rlllllllllrllrrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) := by
  apply EmptyBox.test case41rlllllllllrllrrllrllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrllllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 19 4541) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 19 4541) 3 8299) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrllrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 19 4541) 3 8299) 4 22363) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrllrrllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrllrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 19 4541) 3 8299) 4 22363) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrllrrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 19 4541) 3 8299) 4 22363) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrllrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrlData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 17998) 6 19825) 5 11167) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlllllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrllllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 17998) 6 19825) 5 11167) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrllllrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 17998) 6 19825) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlllrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 17998) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrllrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) 6 21938) 28 49604) 19 4580) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) 6 21938) 28 49604) 19 4580) 1 7083) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) 6 21938) 28 49604) 19 4580) 1 7083) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrllrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) 6 21938) 28 49604) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) 5 11167) 6 21938) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrlrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) 3 10220) 2 18126) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrlrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) 20 4226) 28 27052) 28 57791) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrllrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) 4 22267) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrlrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) 3 9323) 5 9933) 1 12212) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrlrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) 4 21276) 20 3039) 2 19388) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlllrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) 11 22963) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrllrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) 19 7600) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrlrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 25 16382) 25 20168) := by
  apply EmptyBox.test case41rlllllllllrllrrllrlrrData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllllData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrrllll : EmptyBox (config 20 41) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) 20 3907) 1 12373) 2 18947) 5 10826) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrrllllData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrrlllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) 20 3907) 1 12373) 2 18947) 5 10826) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrrlllrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrrllr : EmptyBox (config 20 41) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) 20 3907) 1 12373) 2 18947) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrrllrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) 20 3907) 1 12373) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrllrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 5 9933) 28 26317) 20 3907) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrllrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrlrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 28 24941) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrlrlData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrlrrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 28 24941) 10 14337) 20 3676) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrlrrllData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrlrrlr : EmptyBox (config 20 41) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 28 24941) 10 14337) 20 3676) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrlrrlrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrlrrr : EmptyBox (config 20 41) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) 3 12472) 28 24941) 10 14337) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrlrrrData
  decide +kernel

theorem case41rlllllllllrllrrllrrllllrr : EmptyBox (config 20 41) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 25 16382) 25 20404) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrllllrrData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllrll : EmptyBox (config 20 41) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 3 13560) 25 16382) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllrllData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllrlrlll : EmptyBox (config 20 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 3 13560) 25 16382) 25 19579) 2 19579) 4 22078) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllrlrlllData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllrlrllrl : EmptyBox (config 20 41) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 3 13560) 25 16382) 25 19579) 2 19579) 4 22078) 20 3308) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllrlrllrlData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllrlrllrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 3 13560) 25 16382) 25 19579) 2 19579) 4 22078) 20 3308) 28 26058) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllrlrllrrlData
  decide +kernel

theorem case41rlllllllllrllrrllrrlllrlrllrrrl : EmptyBox (config 20 41) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 41)) 4 19005) 5 20793) 29 83653) 20 20995) 5 12060) 20 15447) 29 48949) 28 93104) 4 26988) 2 23265) 29 28820) 4 23635) 20 11403) 3 7076) 5 6995) 20 5086) 2 20805) 20 2279) 3 10985) 3 14526) 28 68834) 19 7600) 4 20950) 3 13560) 25 16382) 25 19579) 2 19579) 4 22078) 20 3308) 28 26058) 4 22753) := by
  apply EmptyBox.test case41rlllllllllrllrrllrrlllrlrllrrrlData
  decide +kernel
