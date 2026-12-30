module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R17.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R17

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llll : EmptyBox (config 17 0) (setHi (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) := by
  apply EmptyBox.test case00llllData
  decide +kernel

theorem case00lllrl : EmptyBox (config 17 0) (setHi (setLo (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) := by
  apply EmptyBox.test case00lllrlData
  decide +kernel

theorem case00lllrrl : EmptyBox (config 17 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) := by
  apply EmptyBox.test case00lllrrlData
  decide +kernel

theorem case00lllrrr : EmptyBox (config 17 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) := by
  apply EmptyBox.test case00lllrrrData
  decide +kernel

theorem case00llr : EmptyBox (config 17 0) (setLo (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) := by
  apply EmptyBox.test case00llrData
  decide +kernel

theorem case00lr : EmptyBox (config 17 0) (setLo (setHi (seed (config 17 0)) 4 13763) 29 48790) := by
  apply EmptyBox.test case00lrData
  decide +kernel

theorem case00r : EmptyBox (config 17 0) (setLo (seed (config 17 0)) 4 13763) := by
  apply EmptyBox.test case00rData
  decide +kernel

theorem case04lllll : EmptyBox (config 17 4) (setHi (setHi (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) := by
  apply EmptyBox.test case04lllllData
  decide +kernel

theorem case04llllr : EmptyBox (config 17 4) (setLo (setHi (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) := by
  apply EmptyBox.test case04llllrData
  decide +kernel

theorem case04lllrll : EmptyBox (config 17 4) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) := by
  apply EmptyBox.test case04lllrllData
  decide +kernel

theorem case04lllrlr : EmptyBox (config 17 4) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) := by
  apply EmptyBox.test case04lllrlrData
  decide +kernel

theorem case04lllrrll : EmptyBox (config 17 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 2 23265) := by
  apply EmptyBox.test case04lllrrllData
  decide +kernel

theorem case04lllrrlr : EmptyBox (config 17 4) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 2 23265) := by
  apply EmptyBox.test case04lllrrlrData
  decide +kernel

theorem case04lllrrr : EmptyBox (config 17 4) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) := by
  apply EmptyBox.test case04lllrrrData
  decide +kernel

theorem case04llrl : EmptyBox (config 17 4) (setHi (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) := by
  apply EmptyBox.test case04llrlData
  decide +kernel

theorem case04llrrl : EmptyBox (config 17 4) (setHi (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) := by
  apply EmptyBox.test case04llrrlData
  decide +kernel

theorem case04llrrrl : EmptyBox (config 17 4) (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) := by
  apply EmptyBox.test case04llrrrlData
  decide +kernel

theorem case04llrrrrll : EmptyBox (config 17 4) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) 2 23265) 29 32722) := by
  apply EmptyBox.test case04llrrrrllData
  decide +kernel

theorem case04llrrrrlr : EmptyBox (config 17 4) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) 2 23265) 29 32722) := by
  apply EmptyBox.test case04llrrrrlrData
  decide +kernel

theorem case04llrrrrr : EmptyBox (config 17 4) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) 2 23265) := by
  apply EmptyBox.test case04llrrrrrData
  decide +kernel

theorem case04lr : EmptyBox (config 17 4) (setLo (setHi (seed (config 17 4)) 4 13763) 29 48790) := by
  apply EmptyBox.test case04lrData
  decide +kernel

theorem case04r : EmptyBox (config 17 4) (setLo (seed (config 17 4)) 4 13763) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case08 : EmptyBox (config 17 8) (seed (config 17 8)) := by
  apply EmptyBox.test case08Data
  decide +kernel

theorem case12l : EmptyBox (config 17 12) (setHi (seed (config 17 12)) 4 19005) := by
  apply EmptyBox.test case12lData
  decide +kernel

theorem case12r : EmptyBox (config 17 12) (setLo (seed (config 17 12)) 4 19005) := by
  apply EmptyBox.test case12rData
  decide +kernel

theorem case20 : EmptyBox (config 17 20) (seed (config 17 20)) := by
  apply EmptyBox.test case20Data
  decide +kernel

theorem case28lll : EmptyBox (config 17 28) (setHi (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case28lllData
  decide +kernel

theorem case28llrll : EmptyBox (config 17 28) (setHi (setHi (setLo (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) 29 48790) 2 9503) := by
  apply EmptyBox.test case28llrllData
  decide +kernel

theorem case28llrlr : EmptyBox (config 17 28) (setLo (setHi (setLo (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) 29 48790) 2 9503) := by
  apply EmptyBox.test case28llrlrData
  decide +kernel

theorem case28llrr : EmptyBox (config 17 28) (setLo (setLo (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) 29 48790) := by
  apply EmptyBox.test case28llrrData
  decide +kernel

theorem case28lr : EmptyBox (config 17 28) (setLo (setHi (seed (config 17 28)) 4 19005) 5 13763) := by
  apply EmptyBox.test case28lrData
  decide +kernel

theorem case28rll : EmptyBox (config 17 28) (setHi (setHi (setLo (seed (config 17 28)) 4 19005) 5 13763) 29 48790) := by
  apply EmptyBox.test case28rllData
  decide +kernel

theorem case28rlr : EmptyBox (config 17 28) (setLo (setHi (setLo (seed (config 17 28)) 4 19005) 5 13763) 29 48790) := by
  apply EmptyBox.test case28rlrData
  decide +kernel

theorem case28rr : EmptyBox (config 17 28) (setLo (setLo (seed (config 17 28)) 4 19005) 5 13763) := by
  apply EmptyBox.test case28rrData
  decide +kernel

theorem case32llllll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 2 23265) := by
  apply EmptyBox.test case32llllllData
  decide +kernel

theorem case32lllllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 2 23265) := by
  apply EmptyBox.test case32lllllrData
  decide +kernel

theorem case32llllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) := by
  apply EmptyBox.test case32llllrData
  decide +kernel
