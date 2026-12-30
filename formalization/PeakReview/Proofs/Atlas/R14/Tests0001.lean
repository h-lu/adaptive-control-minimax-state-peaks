module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R14.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case08llrlllrl : EmptyBox (config 14 8) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 29 60426) := by
  apply EmptyBox.test case08llrlllrlData
  decide +kernel

theorem case08llrlllrr : EmptyBox (config 14 8) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 29 60426) := by
  apply EmptyBox.test case08llrlllrrData
  decide +kernel

theorem case08llrllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) := by
  apply EmptyBox.test case08llrllrData
  decide +kernel

theorem case08llrlr : EmptyBox (config 14 8) (setLo (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) := by
  apply EmptyBox.test case08llrlrData
  decide +kernel

theorem case08llrr : EmptyBox (config 14 8) (setLo (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) := by
  apply EmptyBox.test case08llrrData
  decide +kernel

theorem case08lr : EmptyBox (config 14 8) (setLo (setHi (seed (config 14 8)) 4 17198) 5 19005) := by
  apply EmptyBox.test case08lrData
  decide +kernel

theorem case08r : EmptyBox (config 14 8) (setLo (seed (config 14 8)) 4 17198) := by
  apply EmptyBox.test case08rData
  decide +kernel

theorem case12llllllll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) 5 6055) 4 3033) := by
  apply EmptyBox.test case12llllllllData
  decide +kernel

theorem case12lllllllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) 5 6055) 4 3033) := by
  apply EmptyBox.test case12lllllllrData
  decide +kernel

theorem case12llllllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) 5 6055) := by
  apply EmptyBox.test case12llllllrData
  decide +kernel

theorem case12lllllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) := by
  apply EmptyBox.test case12lllllrData
  decide +kernel

theorem case12llllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) := by
  apply EmptyBox.test case12llllrData
  decide +kernel

theorem case12lllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) := by
  apply EmptyBox.test case12lllrData
  decide +kernel

theorem case12llrllll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) 29 76494) 4 5784) := by
  apply EmptyBox.test case12llrllllData
  decide +kernel

theorem case12llrlllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) 29 76494) 4 5784) := by
  apply EmptyBox.test case12llrlllrData
  decide +kernel

theorem case12llrllr : EmptyBox (config 14 12) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) 29 76494) := by
  apply EmptyBox.test case12llrllrData
  decide +kernel

theorem case12llrlr : EmptyBox (config 14 12) (setLo (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) := by
  apply EmptyBox.test case12llrlrData
  decide +kernel

theorem case12llrr : EmptyBox (config 14 12) (setLo (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) := by
  apply EmptyBox.test case12llrrData
  decide +kernel

theorem case12lr : EmptyBox (config 14 12) (setLo (setHi (seed (config 14 12)) 4 17195) 5 19005) := by
  apply EmptyBox.test case12lrData
  decide +kernel

theorem case12r : EmptyBox (config 14 12) (setLo (seed (config 14 12)) 4 17195) := by
  apply EmptyBox.test case12rData
  decide +kernel

theorem case20llllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) 5 7360) 2 8347) := by
  apply EmptyBox.test case20llllllData
  decide +kernel

theorem case20lllllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) 5 7360) 2 8347) := by
  apply EmptyBox.test case20lllllrData
  decide +kernel

theorem case20llllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) 5 7360) := by
  apply EmptyBox.test case20llllrData
  decide +kernel

theorem case20lllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) := by
  apply EmptyBox.test case20lllrData
  decide +kernel

theorem case20llrlllllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 5 5624) 4 3708) := by
  apply EmptyBox.test case20llrlllllllData
  decide +kernel

theorem case20llrllllllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 5 5624) 4 3708) := by
  apply EmptyBox.test case20llrllllllrData
  decide +kernel

theorem case20llrlllllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 5 5624) := by
  apply EmptyBox.test case20llrlllllrData
  decide +kernel

theorem case20llrllllrll : EmptyBox (config 14 20) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 20 14060) 5 5624) := by
  apply EmptyBox.test case20llrllllrllData
  decide +kernel

theorem case20llrllllrlr : EmptyBox (config 14 20) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 20 14060) 5 5624) := by
  apply EmptyBox.test case20llrllllrlrData
  decide +kernel

theorem case20llrllllrr : EmptyBox (config 14 20) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 20 14060) := by
  apply EmptyBox.test case20llrllllrrData
  decide +kernel

theorem case20llrlllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) := by
  apply EmptyBox.test case20llrlllrData
  decide +kernel

theorem case20llrllrllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) 5 5624) 4 6393) := by
  apply EmptyBox.test case20llrllrllllData
  decide +kernel

theorem case20llrllrlllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) 5 5624) 4 6393) := by
  apply EmptyBox.test case20llrllrlllrData
  decide +kernel

theorem case20llrllrllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) 5 5624) := by
  apply EmptyBox.test case20llrllrllrData
  decide +kernel

theorem case20llrllrlr : EmptyBox (config 14 20) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) := by
  apply EmptyBox.test case20llrllrlrData
  decide +kernel

theorem case20llrllrr : EmptyBox (config 14 20) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) := by
  apply EmptyBox.test case20llrllrrData
  decide +kernel

theorem case20llrlr : EmptyBox (config 14 20) (setLo (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) := by
  apply EmptyBox.test case20llrlrData
  decide +kernel

theorem case20llrr : EmptyBox (config 14 20) (setLo (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) := by
  apply EmptyBox.test case20llrrData
  decide +kernel

theorem case20lr : EmptyBox (config 14 20) (setLo (setHi (seed (config 14 20)) 4 19005) 5 17525) := by
  apply EmptyBox.test case20lrData
  decide +kernel

theorem case20r : EmptyBox (config 14 20) (setLo (seed (config 14 20)) 4 19005) := by
  apply EmptyBox.test case20rData
  decide +kernel

theorem case28llllllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) := by
  apply EmptyBox.test case28llllllllData
  decide +kernel

theorem case28lllllllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3802) 2 3533) := by
  apply EmptyBox.test case28lllllllrllData
  decide +kernel

theorem case28lllllllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3802) 2 3533) := by
  apply EmptyBox.test case28lllllllrlrData
  decide +kernel

theorem case28lllllllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3802) := by
  apply EmptyBox.test case28lllllllrrData
  decide +kernel
