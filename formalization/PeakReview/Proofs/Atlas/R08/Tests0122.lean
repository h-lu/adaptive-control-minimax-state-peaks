module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0122

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case62lrlrrrllrrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) 2 11503) 5 27515) := by
  apply EmptyBox.test case62lrlrrrllrrlrlData
  decide +kernel

theorem case62lrlrrrllrrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) 2 11503) 5 27515) := by
  apply EmptyBox.test case62lrlrrrllrrlrrData
  decide +kernel

theorem case62lrlrrrllrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) := by
  apply EmptyBox.test case62lrlrrrllrrrData
  decide +kernel

theorem case62lrlrrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) := by
  apply EmptyBox.test case62lrlrrrlrData
  decide +kernel

theorem case62lrlrrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) := by
  apply EmptyBox.test case62lrlrrrrData
  decide +kernel

theorem case62lrr : EmptyBox (config 8 62) (setLo (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) := by
  apply EmptyBox.test case62lrrData
  decide +kernel

theorem case62r : EmptyBox (config 8 62) (setLo (seed (config 8 62)) 20 19421) := by
  apply EmptyBox.test case62rData
  decide +kernel

theorem case63lll : EmptyBox (config 8 63) (setHi (setHi (setHi (seed (config 8 63)) 4 19005) 5 14638) 4 10686) := by
  apply EmptyBox.test case63lllData
  decide +kernel

theorem case63llrl : EmptyBox (config 8 63) (setHi (setLo (setHi (setHi (seed (config 8 63)) 4 19005) 5 14638) 4 10686) 5 8490) := by
  apply EmptyBox.test case63llrlData
  decide +kernel

theorem case63llrr : EmptyBox (config 8 63) (setLo (setLo (setHi (setHi (seed (config 8 63)) 4 19005) 5 14638) 4 10686) 5 8490) := by
  apply EmptyBox.test case63llrrData
  decide +kernel

theorem case63lr : EmptyBox (config 8 63) (setLo (setHi (seed (config 8 63)) 4 19005) 5 14638) := by
  apply EmptyBox.test case63lrData
  decide +kernel

theorem case63rllllll : EmptyBox (config 8 63) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25378) 5 6116) := by
  apply EmptyBox.test case63rllllllData
  decide +kernel

theorem case63rlllllr : EmptyBox (config 8 63) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25378) 5 6116) := by
  apply EmptyBox.test case63rlllllrData
  decide +kernel

theorem case63rllllr : EmptyBox (config 8 63) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25378) := by
  apply EmptyBox.test case63rllllrData
  decide +kernel

theorem case63rlllrl : EmptyBox (config 8 63) (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) := by
  apply EmptyBox.test case63rlllrlData
  decide +kernel

theorem case63rlllrrl : EmptyBox (config 8 63) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) := by
  apply EmptyBox.test case63rlllrrlData
  decide +kernel

theorem case63rlllrrrll : EmptyBox (config 8 63) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) 29 32722) 5 14367) := by
  apply EmptyBox.test case63rlllrrrllData
  decide +kernel

theorem case63rlllrrrlr : EmptyBox (config 8 63) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) 29 32722) 5 14367) := by
  apply EmptyBox.test case63rlllrrrlrData
  decide +kernel

theorem case63rlllrrrr : EmptyBox (config 8 63) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) 29 32722) := by
  apply EmptyBox.test case63rlllrrrrData
  decide +kernel

theorem case63rllr : EmptyBox (config 8 63) (setLo (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case63rllrData
  decide +kernel

theorem case63rlr : EmptyBox (config 8 63) (setLo (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) := by
  apply EmptyBox.test case63rlrData
  decide +kernel

theorem case63rrlll : EmptyBox (config 8 63) (setHi (setHi (setHi (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 29 21086) := by
  apply EmptyBox.test case63rrlllData
  decide +kernel

theorem case63rrllr : EmptyBox (config 8 63) (setLo (setHi (setHi (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 29 21086) := by
  apply EmptyBox.test case63rrllrData
  decide +kernel

theorem case63rrlr : EmptyBox (config 8 63) (setLo (setHi (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case63rrlrData
  decide +kernel

theorem case63rrr : EmptyBox (config 8 63) (setLo (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) := by
  apply EmptyBox.test case63rrrData
  decide +kernel
