module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R17.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R17

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case32lllrlll : EmptyBox (config 17 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 2 23265) := by
  apply EmptyBox.test case32lllrlllData
  decide +kernel

theorem case32lllrllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 2 23265) := by
  apply EmptyBox.test case32lllrllrData
  decide +kernel

theorem case32lllrlrllll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) 3 25887) := by
  apply EmptyBox.test case32lllrlrllllData
  decide +kernel

theorem case32lllrlrlllrl : EmptyBox (config 17 32) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) 3 25887) 5 15653) := by
  apply EmptyBox.test case32lllrlrlllrlData
  decide +kernel

theorem case32lllrlrlllrr : EmptyBox (config 17 32) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) 3 25887) 5 15653) := by
  apply EmptyBox.test case32lllrlrlllrrData
  decide +kernel

theorem case32lllrlrllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) := by
  apply EmptyBox.test case32lllrlrllrData
  decide +kernel

theorem case32lllrlrlr : EmptyBox (config 17 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) := by
  apply EmptyBox.test case32lllrlrlrData
  decide +kernel

theorem case32lllrlrr : EmptyBox (config 17 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) := by
  apply EmptyBox.test case32lllrlrrData
  decide +kernel

theorem case32lllrr : EmptyBox (config 17 32) (setLo (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) := by
  apply EmptyBox.test case32lllrrData
  decide +kernel

theorem case32llr : EmptyBox (config 17 32) (setLo (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) := by
  apply EmptyBox.test case32llrData
  decide +kernel

theorem case32lrllll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) := by
  apply EmptyBox.test case32lrllllData
  decide +kernel

theorem case32lrlllrl : EmptyBox (config 17 32) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) := by
  apply EmptyBox.test case32lrlllrlData
  decide +kernel

theorem case32lrlllrrllll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) 2 23265) 4 3352) := by
  apply EmptyBox.test case32lrlllrrllllData
  decide +kernel

theorem case32lrlllrrlllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) 2 23265) 4 3352) := by
  apply EmptyBox.test case32lrlllrrlllrData
  decide +kernel

theorem case32lrlllrrllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) 2 23265) := by
  apply EmptyBox.test case32lrlllrrllrData
  decide +kernel

theorem case32lrlllrrlr : EmptyBox (config 17 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) := by
  apply EmptyBox.test case32lrlllrrlrData
  decide +kernel

theorem case32lrlllrrr : EmptyBox (config 17 32) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) := by
  apply EmptyBox.test case32lrlllrrrData
  decide +kernel

theorem case32lrllrl : EmptyBox (config 17 32) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 23199) := by
  apply EmptyBox.test case32lrllrlData
  decide +kernel

theorem case32lrllrr : EmptyBox (config 17 32) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 23199) := by
  apply EmptyBox.test case32lrllrrData
  decide +kernel

theorem case32lrlr : EmptyBox (config 17 32) (setLo (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) := by
  apply EmptyBox.test case32lrlrData
  decide +kernel

theorem case32lrr : EmptyBox (config 17 32) (setLo (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) := by
  apply EmptyBox.test case32lrrData
  decide +kernel

theorem case32r : EmptyBox (config 17 32) (setLo (seed (config 17 32)) 4 13763) := by
  apply EmptyBox.test case32rData
  decide +kernel

theorem case40l : EmptyBox (config 17 40) (setHi (seed (config 17 40)) 4 19005) := by
  apply EmptyBox.test case40lData
  decide +kernel

theorem case40r : EmptyBox (config 17 40) (setLo (seed (config 17 40)) 4 19005) := by
  apply EmptyBox.test case40rData
  decide +kernel

theorem case48 : EmptyBox (config 17 48) (seed (config 17 48)) := by
  apply EmptyBox.test case48Data
  decide +kernel

theorem case52 : EmptyBox (config 17 52) (seed (config 17 52)) := by
  apply EmptyBox.test case52Data
  decide +kernel

theorem case56ll : EmptyBox (config 17 56) (setHi (setHi (seed (config 17 56)) 4 19005) 5 13763) := by
  apply EmptyBox.test case56llData
  decide +kernel

theorem case56lr : EmptyBox (config 17 56) (setLo (setHi (seed (config 17 56)) 4 19005) 5 13763) := by
  apply EmptyBox.test case56lrData
  decide +kernel

theorem case56r : EmptyBox (config 17 56) (setLo (seed (config 17 56)) 4 19005) := by
  apply EmptyBox.test case56rData
  decide +kernel

theorem case60 : EmptyBox (config 17 60) (seed (config 17 60)) := by
  apply EmptyBox.test case60Data
  decide +kernel
