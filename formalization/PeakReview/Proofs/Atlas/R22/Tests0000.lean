module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R22.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llll : EmptyBox (config 22 0) (setHi (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) := by
  apply EmptyBox.test case00llllData
  decide +kernel

theorem case00lllrll : EmptyBox (config 22 0) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) := by
  apply EmptyBox.test case00lllrllData
  decide +kernel

theorem case00lllrlr : EmptyBox (config 22 0) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) := by
  apply EmptyBox.test case00lllrlrData
  decide +kernel

theorem case00lllrrlll : EmptyBox (config 22 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 5 15516) 3 23265) := by
  apply EmptyBox.test case00lllrrlllData
  decide +kernel

theorem case00lllrrllr : EmptyBox (config 22 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 5 15516) 3 23265) := by
  apply EmptyBox.test case00lllrrllrData
  decide +kernel

theorem case00lllrrlr : EmptyBox (config 22 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 5 15516) := by
  apply EmptyBox.test case00lllrrlrData
  decide +kernel

theorem case00lllrrr : EmptyBox (config 22 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) := by
  apply EmptyBox.test case00lllrrrData
  decide +kernel

theorem case00llrl : EmptyBox (config 22 0) (setHi (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) := by
  apply EmptyBox.test case00llrlData
  decide +kernel

theorem case00llrrlll : EmptyBox (config 22 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) := by
  apply EmptyBox.test case00llrrlllData
  decide +kernel

theorem case00llrrllr : EmptyBox (config 22 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) := by
  apply EmptyBox.test case00llrrllrData
  decide +kernel

theorem case00llrrlrll : EmptyBox (config 22 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) 4 3215) := by
  apply EmptyBox.test case00llrrlrllData
  decide +kernel

theorem case00llrrlrlr : EmptyBox (config 22 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) 4 3215) := by
  apply EmptyBox.test case00llrrlrlrData
  decide +kernel

theorem case00llrrlrr : EmptyBox (config 22 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) := by
  apply EmptyBox.test case00llrrlrrData
  decide +kernel

theorem case00llrrr : EmptyBox (config 22 0) (setLo (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) := by
  apply EmptyBox.test case00llrrrData
  decide +kernel

theorem case00lrllll : EmptyBox (config 22 0) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) 4 7790) 5 6393) := by
  apply EmptyBox.test case00lrllllData
  decide +kernel

theorem case00lrlllr : EmptyBox (config 22 0) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) 4 7790) 5 6393) := by
  apply EmptyBox.test case00lrlllrData
  decide +kernel

theorem case00lrllr : EmptyBox (config 22 0) (setLo (setHi (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) 4 7790) := by
  apply EmptyBox.test case00lrllrData
  decide +kernel

theorem case00lrlr : EmptyBox (config 22 0) (setLo (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) := by
  apply EmptyBox.test case00lrlrData
  decide +kernel

theorem case00lrr : EmptyBox (config 22 0) (setLo (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) := by
  apply EmptyBox.test case00lrrData
  decide +kernel

theorem case00r : EmptyBox (config 22 0) (setLo (seed (config 22 0)) 4 13763) := by
  apply EmptyBox.test case00rData
  decide +kernel

theorem case04lllll : EmptyBox (config 22 4) (setHi (setHi (setHi (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 5 11023) 2 25887) := by
  apply EmptyBox.test case04lllllData
  decide +kernel

theorem case04llllr : EmptyBox (config 22 4) (setLo (setHi (setHi (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 5 11023) 2 25887) := by
  apply EmptyBox.test case04llllrData
  decide +kernel

theorem case04lllr : EmptyBox (config 22 4) (setLo (setHi (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 5 11023) := by
  apply EmptyBox.test case04lllrData
  decide +kernel

theorem case04llrl : EmptyBox (config 22 4) (setHi (setLo (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 29 21088) := by
  apply EmptyBox.test case04llrlData
  decide +kernel

theorem case04llrrl : EmptyBox (config 22 4) (setHi (setLo (setLo (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 29 21088) 4 5780) := by
  apply EmptyBox.test case04llrrlData
  decide +kernel

theorem case04llrrr : EmptyBox (config 22 4) (setLo (setLo (setLo (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 29 21088) 4 5780) := by
  apply EmptyBox.test case04llrrrData
  decide +kernel

theorem case04lr : EmptyBox (config 22 4) (setLo (setHi (seed (config 22 4)) 4 13763) 29 48790) := by
  apply EmptyBox.test case04lrData
  decide +kernel

theorem case04r : EmptyBox (config 22 4) (setLo (seed (config 22 4)) 4 13763) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case08llll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 8085) := by
  apply EmptyBox.test case08llllData
  decide +kernel

theorem case08lllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 8085) := by
  apply EmptyBox.test case08lllrData
  decide +kernel

theorem case08llrllllllll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) 29 76494) 4 3371) := by
  apply EmptyBox.test case08llrllllllllData
  decide +kernel

theorem case08llrlllllllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) 29 76494) 4 3371) := by
  apply EmptyBox.test case08llrlllllllrData
  decide +kernel

theorem case08llrllllllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) 29 76494) := by
  apply EmptyBox.test case08llrllllllrData
  decide +kernel

theorem case08llrlllllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) := by
  apply EmptyBox.test case08llrlllllrData
  decide +kernel

theorem case08llrllllr : EmptyBox (config 22 8) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) := by
  apply EmptyBox.test case08llrllllrData
  decide +kernel
