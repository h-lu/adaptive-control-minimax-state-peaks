module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R09.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R09

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llll : EmptyBox (config 9 0) (setHi (setHi (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) 5 19005) := by
  apply EmptyBox.test case00llllData
  decide +kernel

theorem case00lllrl : EmptyBox (config 9 0) (setHi (setLo (setHi (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) 5 19005) 29 21086) := by
  apply EmptyBox.test case00lllrlData
  decide +kernel

theorem case00lllrr : EmptyBox (config 9 0) (setLo (setLo (setHi (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) 5 19005) 29 21086) := by
  apply EmptyBox.test case00lllrrData
  decide +kernel

theorem case00llr : EmptyBox (config 9 0) (setLo (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) := by
  apply EmptyBox.test case00llrData
  decide +kernel

theorem case00lr : EmptyBox (config 9 0) (setLo (setHi (seed (config 9 0)) 4 13763) 20 14060) := by
  apply EmptyBox.test case00lrData
  decide +kernel

theorem case00r : EmptyBox (config 9 0) (setLo (seed (config 9 0)) 4 13763) := by
  apply EmptyBox.test case00rData
  decide +kernel

theorem case04lll : EmptyBox (config 9 4) (setHi (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) := by
  apply EmptyBox.test case04lllData
  decide +kernel

theorem case04llrll : EmptyBox (config 9 4) (setHi (setHi (setLo (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) 20 14060) 2 23265) := by
  apply EmptyBox.test case04llrllData
  decide +kernel

theorem case04llrlr : EmptyBox (config 9 4) (setLo (setHi (setLo (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) 20 14060) 2 23265) := by
  apply EmptyBox.test case04llrlrData
  decide +kernel

theorem case04llrr : EmptyBox (config 9 4) (setLo (setLo (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) 20 14060) := by
  apply EmptyBox.test case04llrrData
  decide +kernel

theorem case04lr : EmptyBox (config 9 4) (setLo (setHi (seed (config 9 4)) 4 13763) 29 48790) := by
  apply EmptyBox.test case04lrData
  decide +kernel

theorem case04r : EmptyBox (config 9 4) (setLo (seed (config 9 4)) 4 13763) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case08 : EmptyBox (config 9 8) (seed (config 9 8)) := by
  apply EmptyBox.test case08Data
  decide +kernel

theorem case12 : EmptyBox (config 9 12) (seed (config 9 12)) := by
  apply EmptyBox.test case12Data
  decide +kernel

theorem case20 : EmptyBox (config 9 20) (seed (config 9 20)) := by
  apply EmptyBox.test case20Data
  decide +kernel

theorem case28lll : EmptyBox (config 9 28) (setHi (setHi (setHi (seed (config 9 28)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case28lllData
  decide +kernel

theorem case28llr : EmptyBox (config 9 28) (setLo (setHi (setHi (seed (config 9 28)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case28llrData
  decide +kernel

theorem case28lr : EmptyBox (config 9 28) (setLo (setHi (seed (config 9 28)) 4 19005) 5 13763) := by
  apply EmptyBox.test case28lrData
  decide +kernel

theorem case28r : EmptyBox (config 9 28) (setLo (seed (config 9 28)) 4 19005) := by
  apply EmptyBox.test case28rData
  decide +kernel

theorem case32lllllll : EmptyBox (config 9 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) := by
  apply EmptyBox.test case32lllllllData
  decide +kernel

theorem case32llllllrll : EmptyBox (config 9 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) 2 23265) := by
  apply EmptyBox.test case32llllllrllData
  decide +kernel

theorem case32llllllrlr : EmptyBox (config 9 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) 2 23265) := by
  apply EmptyBox.test case32llllllrlrData
  decide +kernel

theorem case32llllllrrl : EmptyBox (config 9 32) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) 2 23630) := by
  apply EmptyBox.test case32llllllrrlData
  decide +kernel

theorem case32llllllrrr : EmptyBox (config 9 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) 2 23630) := by
  apply EmptyBox.test case32llllllrrrData
  decide +kernel

theorem case32lllllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) := by
  apply EmptyBox.test case32lllllrData
  decide +kernel

theorem case32llllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) := by
  apply EmptyBox.test case32llllrData
  decide +kernel

theorem case32lllrll : EmptyBox (config 9 32) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 4 3207) := by
  apply EmptyBox.test case32lllrllData
  decide +kernel

theorem case32lllrlr : EmptyBox (config 9 32) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 4 3207) := by
  apply EmptyBox.test case32lllrlrData
  decide +kernel

theorem case32lllrr : EmptyBox (config 9 32) (setLo (setLo (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) := by
  apply EmptyBox.test case32lllrrData
  decide +kernel

theorem case32llr : EmptyBox (config 9 32) (setLo (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) := by
  apply EmptyBox.test case32llrData
  decide +kernel

theorem case32lrlll : EmptyBox (config 9 32) (setHi (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) := by
  apply EmptyBox.test case32lrlllData
  decide +kernel

theorem case32lrllrlll : EmptyBox (config 9 32) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) := by
  apply EmptyBox.test case32lrllrlllData
  decide +kernel

theorem case32lrllrllrlll : EmptyBox (config 9 32) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) 29 32722) 4 3087) := by
  apply EmptyBox.test case32lrllrllrlllData
  decide +kernel

theorem case32lrllrllrllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) 29 32722) 4 3087) := by
  apply EmptyBox.test case32lrllrllrllrData
  decide +kernel

theorem case32lrllrllrlr : EmptyBox (config 9 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) 29 32722) := by
  apply EmptyBox.test case32lrllrllrlrData
  decide +kernel

theorem case32lrllrllrr : EmptyBox (config 9 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) := by
  apply EmptyBox.test case32lrllrllrrData
  decide +kernel

theorem case32lrllrlr : EmptyBox (config 9 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) := by
  apply EmptyBox.test case32lrllrlrData
  decide +kernel

theorem case32lrllrr : EmptyBox (config 9 32) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) := by
  apply EmptyBox.test case32lrllrrData
  decide +kernel

theorem case32lrlr : EmptyBox (config 9 32) (setLo (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case32lrlrData
  decide +kernel

theorem case32lrr : EmptyBox (config 9 32) (setLo (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) := by
  apply EmptyBox.test case32lrrData
  decide +kernel

theorem case32r : EmptyBox (config 9 32) (setLo (seed (config 9 32)) 4 13763) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case40 : EmptyBox (config 9 40) (seed (config 9 40)) := by
  apply EmptyBox.test case40Data
  decide +kernel

theorem case48 : EmptyBox (config 9 48) (seed (config 9 48)) := by
  apply EmptyBox.test case48Data
  decide +kernel

theorem case52 : EmptyBox (config 9 52) (seed (config 9 52)) := by
  apply EmptyBox.test case52Data
  decide +kernel
