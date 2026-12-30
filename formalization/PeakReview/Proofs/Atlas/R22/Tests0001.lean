module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R22.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case08llrlllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) := by
  apply EmptyBox.test case08llrlllrData
  decide +kernel

theorem case08llrllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) := by
  apply EmptyBox.test case08llrllrData
  decide +kernel

theorem case08llrlr : EmptyBox (config 22 8) (setLo (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) := by
  apply EmptyBox.test case08llrlrData
  decide +kernel

theorem case08llrr : EmptyBox (config 22 8) (setLo (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) := by
  apply EmptyBox.test case08llrrData
  decide +kernel

theorem case08lr : EmptyBox (config 22 8) (setLo (setHi (seed (config 22 8)) 4 19005) 5 19005) := by
  apply EmptyBox.test case08lrData
  decide +kernel

theorem case08r : EmptyBox (config 22 8) (setLo (seed (config 22 8)) 4 19005) := by
  apply EmptyBox.test case08rData
  decide +kernel

theorem case12lllllllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) 2 21896) 4 3387) := by
  apply EmptyBox.test case12lllllllllData
  decide +kernel

theorem case12llllllllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) 2 21896) 4 3387) := by
  apply EmptyBox.test case12llllllllrData
  decide +kernel

theorem case12lllllllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) 2 21896) := by
  apply EmptyBox.test case12lllllllrData
  decide +kernel

theorem case12llllllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) := by
  apply EmptyBox.test case12llllllrData
  decide +kernel

theorem case12lllllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) := by
  apply EmptyBox.test case12lllllrData
  decide +kernel

theorem case12llllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) := by
  apply EmptyBox.test case12llllrData
  decide +kernel

theorem case12lllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) := by
  apply EmptyBox.test case12lllrData
  decide +kernel

theorem case12llrllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 29 76494) 4 6393) := by
  apply EmptyBox.test case12llrllllData
  decide +kernel

theorem case12llrlllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 29 76494) 4 6393) := by
  apply EmptyBox.test case12llrlllrData
  decide +kernel

theorem case12llrllr : EmptyBox (config 22 12) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 29 76494) := by
  apply EmptyBox.test case12llrllrData
  decide +kernel

theorem case12llrlr : EmptyBox (config 22 12) (setLo (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) := by
  apply EmptyBox.test case12llrlrData
  decide +kernel

theorem case12llrrll : EmptyBox (config 22 12) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 29 76494) 5 11023) := by
  apply EmptyBox.test case12llrrllData
  decide +kernel

theorem case12llrrlr : EmptyBox (config 22 12) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 29 76494) 5 11023) := by
  apply EmptyBox.test case12llrrlrData
  decide +kernel

theorem case12llrrr : EmptyBox (config 22 12) (setLo (setLo (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 29 76494) := by
  apply EmptyBox.test case12llrrrData
  decide +kernel

theorem case12lr : EmptyBox (config 22 12) (setLo (setHi (seed (config 22 12)) 4 19005) 5 19005) := by
  apply EmptyBox.test case12lrData
  decide +kernel

theorem case12r : EmptyBox (config 22 12) (setLo (seed (config 22 12)) 4 19005) := by
  apply EmptyBox.test case12rData
  decide +kernel

theorem case20lllllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) 2 6881) := by
  apply EmptyBox.test case20lllllllData
  decide +kernel

theorem case20llllllrl : EmptyBox (config 22 20) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) 2 6881) 2 10872) := by
  apply EmptyBox.test case20llllllrlData
  decide +kernel

theorem case20llllllrr : EmptyBox (config 22 20) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) 2 6881) 2 10872) := by
  apply EmptyBox.test case20llllllrrData
  decide +kernel

theorem case20lllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) := by
  apply EmptyBox.test case20lllllrData
  decide +kernel

theorem case20llllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) := by
  apply EmptyBox.test case20llllrData
  decide +kernel

theorem case20lllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) := by
  apply EmptyBox.test case20lllrData
  decide +kernel

theorem case20llr : EmptyBox (config 22 20) (setLo (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) := by
  apply EmptyBox.test case20llrData
  decide +kernel

theorem case20lrlllllllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) 2 9503) 4 3708) := by
  apply EmptyBox.test case20lrlllllllllData
  decide +kernel

theorem case20lrllllllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) 2 9503) 4 3708) := by
  apply EmptyBox.test case20lrllllllllrData
  decide +kernel

theorem case20lrlllllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) 2 9503) := by
  apply EmptyBox.test case20lrlllllllrData
  decide +kernel

theorem case20lrllllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) := by
  apply EmptyBox.test case20lrllllllrData
  decide +kernel

theorem case20lrlllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) := by
  apply EmptyBox.test case20lrlllllrData
  decide +kernel

theorem case20lrllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) := by
  apply EmptyBox.test case20lrllllrData
  decide +kernel

theorem case20lrlllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) := by
  apply EmptyBox.test case20lrlllrData
  decide +kernel

theorem case20lrllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) := by
  apply EmptyBox.test case20lrllrData
  decide +kernel

theorem case20lrlr : EmptyBox (config 22 20) (setLo (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) := by
  apply EmptyBox.test case20lrlrData
  decide +kernel

theorem case20lrr : EmptyBox (config 22 20) (setLo (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) := by
  apply EmptyBox.test case20lrrData
  decide +kernel

theorem case20r : EmptyBox (config 22 20) (setLo (seed (config 22 20)) 4 19005) := by
  apply EmptyBox.test case20rData
  decide +kernel

theorem case28llllllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) := by
  apply EmptyBox.test case28llllllllData
  decide +kernel

theorem case28lllllllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) 2 10872) := by
  apply EmptyBox.test case28lllllllrlllData
  decide +kernel

theorem case28lllllllrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) 2 10872) 4 3708) := by
  apply EmptyBox.test case28lllllllrllrlData
  decide +kernel
