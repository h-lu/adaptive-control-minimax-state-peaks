module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R21.Data0007

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R21

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (seed (config 21 0)) 4 13763) 29 48790) 29 76494) 5 19005) := by
  apply EmptyBox.test case00lrlrData
  decide +kernel

theorem case00lrr : EmptyBox (config 21 0) (setLo (setLo (setHi (seed (config 21 0)) 4 13763) 29 48790) 29 76494) := by
  apply EmptyBox.test case00lrrData
  decide +kernel

theorem case00r : EmptyBox (config 21 0) (setLo (seed (config 21 0)) 4 13763) := by
  apply EmptyBox.test case00rData
  decide +kernel

theorem case02l : EmptyBox (config 21 2) (setHi (seed (config 21 2)) 5 19005) := by
  apply EmptyBox.test case02lData
  decide +kernel

theorem case02r : EmptyBox (config 21 2) (setLo (seed (config 21 2)) 5 19005) := by
  apply EmptyBox.test case02rData
  decide +kernel

theorem case10lll : EmptyBox (config 21 10) (setHi (setHi (setHi (seed (config 21 10)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case10lllData
  decide +kernel

theorem case10llr : EmptyBox (config 21 10) (setLo (setHi (setHi (seed (config 21 10)) 4 19005) 5 13763) 4 11023) := by
  apply EmptyBox.test case10llrData
  decide +kernel

theorem case10lr : EmptyBox (config 21 10) (setLo (setHi (seed (config 21 10)) 4 19005) 5 13763) := by
  apply EmptyBox.test case10lrData
  decide +kernel

theorem case10r : EmptyBox (config 21 10) (setLo (seed (config 21 10)) 4 19005) := by
  apply EmptyBox.test case10rData
  decide +kernel

theorem case16 : EmptyBox (config 21 16) (seed (config 21 16)) := by
  apply EmptyBox.test case16Data
  decide +kernel

theorem case18 : EmptyBox (config 21 18) (seed (config 21 18)) := by
  apply EmptyBox.test case18Data
  decide +kernel

theorem case26lllll : EmptyBox (config 21 26) (setHi (setHi (setHi (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 3 6881) 28 58641) := by
  apply EmptyBox.test case26lllllData
  decide +kernel

theorem case26llllr : EmptyBox (config 21 26) (setLo (setHi (setHi (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 3 6881) 28 58641) := by
  apply EmptyBox.test case26llllrData
  decide +kernel

theorem case26lllr : EmptyBox (config 21 26) (setLo (setHi (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 3 6881) := by
  apply EmptyBox.test case26lllrData
  decide +kernel

theorem case26llrlll : EmptyBox (config 21 26) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) 4 15653) := by
  apply EmptyBox.test case26llrlllData
  decide +kernel

theorem case26llrllr : EmptyBox (config 21 26) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) 4 15653) := by
  apply EmptyBox.test case26llrllrData
  decide +kernel

theorem case26llrlr : EmptyBox (config 21 26) (setLo (setHi (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) := by
  apply EmptyBox.test case26llrlrData
  decide +kernel

theorem case26llrr : EmptyBox (config 21 26) (setLo (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) := by
  apply EmptyBox.test case26llrrData
  decide +kernel

theorem case26lr : EmptyBox (config 21 26) (setLo (setHi (seed (config 21 26)) 4 19005) 5 13763) := by
  apply EmptyBox.test case26lrData
  decide +kernel

theorem case26r : EmptyBox (config 21 26) (setLo (seed (config 21 26)) 4 19005) := by
  apply EmptyBox.test case26rData
  decide +kernel

theorem case32llllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) := by
  apply EmptyBox.test case32llllllData
  decide +kernel

theorem case32lllllrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) := by
  apply EmptyBox.test case32lllllrlllData
  decide +kernel

theorem case32lllllrllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) 29 37154) 29 32267) := by
  apply EmptyBox.test case32lllllrllrllData
  decide +kernel

theorem case32lllllrllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) 29 37154) 29 32267) := by
  apply EmptyBox.test case32lllllrllrlrData
  decide +kernel

theorem case32lllllrllrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) 29 37154) := by
  apply EmptyBox.test case32lllllrllrrData
  decide +kernel

theorem case32lllllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) := by
  apply EmptyBox.test case32lllllrlrData
  decide +kernel

theorem case32lllllrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) := by
  apply EmptyBox.test case32lllllrrData
  decide +kernel

theorem case32llllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) := by
  apply EmptyBox.test case32llllrData
  decide +kernel

theorem case32lllrllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 2 23265) 4 3352) := by
  apply EmptyBox.test case32lllrllllData
  decide +kernel

theorem case32lllrlllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 2 23265) 4 3352) := by
  apply EmptyBox.test case32lllrlllrData
  decide +kernel

theorem case32lllrllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 2 23265) := by
  apply EmptyBox.test case32lllrllrData
  decide +kernel

theorem case32lllrlrlllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 2 23265) 29 29990) := by
  apply EmptyBox.test case32lllrlrlllllData
  decide +kernel

theorem case32lllrlrllllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 2 23265) 29 29990) := by
  apply EmptyBox.test case32lllrlrllllrData
  decide +kernel

theorem case32lllrlrlllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 2 23265) := by
  apply EmptyBox.test case32lllrlrlllrData
  decide +kernel

theorem case32lllrlrllrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) := by
  apply EmptyBox.test case32lllrlrllrlllData
  decide +kernel

theorem case32lllrlrllrllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) 29 29990) 3 29878) := by
  apply EmptyBox.test case32lllrlrllrllrllData
  decide +kernel

theorem case32lllrlrllrllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) 29 29990) 3 29878) := by
  apply EmptyBox.test case32lllrlrllrllrlrData
  decide +kernel

theorem case32lllrlrllrllrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) 29 29990) := by
  apply EmptyBox.test case32lllrlrllrllrrData
  decide +kernel

theorem case32lllrlrllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) := by
  apply EmptyBox.test case32lllrlrllrlrData
  decide +kernel

theorem case32lllrlrllrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) := by
  apply EmptyBox.test case32lllrlrllrrData
  decide +kernel

theorem case32lllrlrlrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) 3 25887) := by
  apply EmptyBox.test case32lllrlrlrlllData
  decide +kernel
