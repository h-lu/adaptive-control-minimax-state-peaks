module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R14.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llll : EmptyBox (config 14 0) (setHi (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) := by
  apply EmptyBox.test case00llllData
  decide +kernel

theorem case00lllrll : EmptyBox (config 14 0) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) := by
  apply EmptyBox.test case00lllrllData
  decide +kernel

theorem case00lllrlrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) 4 5780) := by
  apply EmptyBox.test case00lllrlrlData
  decide +kernel

theorem case00lllrlrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) 4 5780) := by
  apply EmptyBox.test case00lllrlrrData
  decide +kernel

theorem case00lllrrlll : EmptyBox (config 14 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) 29 28728) := by
  apply EmptyBox.test case00lllrrlllData
  decide +kernel

theorem case00lllrrllr : EmptyBox (config 14 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) 29 28728) := by
  apply EmptyBox.test case00lllrrllrData
  decide +kernel

theorem case00lllrrlrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) 5 14651) := by
  apply EmptyBox.test case00lllrrlrlData
  decide +kernel

theorem case00lllrrlrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) 5 14651) := by
  apply EmptyBox.test case00lllrrlrrData
  decide +kernel

theorem case00lllrrr : EmptyBox (config 14 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) := by
  apply EmptyBox.test case00lllrrrData
  decide +kernel

theorem case00llrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) := by
  apply EmptyBox.test case00llrlData
  decide +kernel

theorem case00llrrlll : EmptyBox (config 14 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) 2 25887) := by
  apply EmptyBox.test case00llrrlllData
  decide +kernel

theorem case00llrrllrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) 2 25887) 5 26988) := by
  apply EmptyBox.test case00llrrllrlData
  decide +kernel

theorem case00llrrllrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) 2 25887) 5 26988) := by
  apply EmptyBox.test case00llrrllrrData
  decide +kernel

theorem case00llrrlr : EmptyBox (config 14 0) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) := by
  apply EmptyBox.test case00llrrlrData
  decide +kernel

theorem case00llrrr : EmptyBox (config 14 0) (setLo (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) := by
  apply EmptyBox.test case00llrrrData
  decide +kernel

theorem case00lrll : EmptyBox (config 14 0) (setHi (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) := by
  apply EmptyBox.test case00lrllData
  decide +kernel

theorem case00lrlrllll : EmptyBox (config 14 0) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) 20 14060) 5 6393) := by
  apply EmptyBox.test case00lrlrllllData
  decide +kernel

theorem case00lrlrlllr : EmptyBox (config 14 0) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) 20 14060) 5 6393) := by
  apply EmptyBox.test case00lrlrlllrData
  decide +kernel

theorem case00lrlrllr : EmptyBox (config 14 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) 20 14060) := by
  apply EmptyBox.test case00lrlrllrData
  decide +kernel

theorem case00lrlrlr : EmptyBox (config 14 0) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) := by
  apply EmptyBox.test case00lrlrlrData
  decide +kernel

theorem case00lrlrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) := by
  apply EmptyBox.test case00lrlrrData
  decide +kernel

theorem case00lrr : EmptyBox (config 14 0) (setLo (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) := by
  apply EmptyBox.test case00lrrData
  decide +kernel

theorem case00r : EmptyBox (config 14 0) (setLo (seed (config 14 0)) 4 13763) := by
  apply EmptyBox.test case00rData
  decide +kernel

theorem case04lllll : EmptyBox (config 14 4) (setHi (setHi (setHi (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) := by
  apply EmptyBox.test case04lllllData
  decide +kernel

theorem case04llllr : EmptyBox (config 14 4) (setLo (setHi (setHi (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) := by
  apply EmptyBox.test case04llllrData
  decide +kernel

theorem case04lllr : EmptyBox (config 14 4) (setLo (setHi (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) 2 25887) := by
  apply EmptyBox.test case04lllrData
  decide +kernel

theorem case04llr : EmptyBox (config 14 4) (setLo (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) := by
  apply EmptyBox.test case04llrData
  decide +kernel

theorem case04lr : EmptyBox (config 14 4) (setLo (setHi (seed (config 14 4)) 4 13763) 29 48790) := by
  apply EmptyBox.test case04lrData
  decide +kernel

theorem case04r : EmptyBox (config 14 4) (setLo (seed (config 14 4)) 4 13763) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case08lllll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 5 10439) 4 7223) := by
  apply EmptyBox.test case08lllllData
  decide +kernel

theorem case08llllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 5 10439) 4 7223) := by
  apply EmptyBox.test case08llllrData
  decide +kernel

theorem case08lllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 5 10439) := by
  apply EmptyBox.test case08lllrData
  decide +kernel

theorem case08llrlllllll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) 5 3708) := by
  apply EmptyBox.test case08llrlllllllData
  decide +kernel

theorem case08llrllllllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) 5 3708) := by
  apply EmptyBox.test case08llrllllllrData
  decide +kernel

theorem case08llrlllllrl : EmptyBox (config 14 8) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) 29 60426) := by
  apply EmptyBox.test case08llrlllllrlData
  decide +kernel

theorem case08llrlllllrr : EmptyBox (config 14 8) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) 29 60426) := by
  apply EmptyBox.test case08llrlllllrrData
  decide +kernel

theorem case08llrllllrl : EmptyBox (config 14 8) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 2 23265) := by
  apply EmptyBox.test case08llrllllrlData
  decide +kernel

theorem case08llrllllrr : EmptyBox (config 14 8) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 2 23265) := by
  apply EmptyBox.test case08llrllllrrData
  decide +kernel
