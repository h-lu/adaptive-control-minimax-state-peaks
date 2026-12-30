module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0003

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case03lrrlllllrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) := by
  apply EmptyBox.test case03lrrlllllrlrrData
  decide +kernel

theorem case03lrrlllllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) := by
  apply EmptyBox.test case03lrrlllllrrData
  decide +kernel

theorem case03lrrllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) := by
  apply EmptyBox.test case03lrrllllrData
  decide +kernel

theorem case03lrrlllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) := by
  apply EmptyBox.test case03lrrlllrData
  decide +kernel

theorem case03lrrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) := by
  apply EmptyBox.test case03lrrllrData
  decide +kernel

theorem case03lrrlrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 20 14185) 4 24785) := by
  apply EmptyBox.test case03lrrlrlllData
  decide +kernel

theorem case03lrrlrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 20 14185) 4 24785) := by
  apply EmptyBox.test case03lrrlrllrData
  decide +kernel

theorem case03lrrlrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 20 14185) := by
  apply EmptyBox.test case03lrrlrlrData
  decide +kernel

theorem case03lrrlrrlllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) 2 29418) 5 26559) := by
  apply EmptyBox.test case03lrrlrrlllllData
  decide +kernel

theorem case03lrrlrrllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) 2 29418) 5 26559) := by
  apply EmptyBox.test case03lrrlrrllllrData
  decide +kernel

theorem case03lrrlrrlllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) 2 29418) := by
  apply EmptyBox.test case03lrrlrrlllrData
  decide +kernel

theorem case03lrrlrrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) := by
  apply EmptyBox.test case03lrrlrrllrData
  decide +kernel

theorem case03lrrlrrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) := by
  apply EmptyBox.test case03lrrlrrlrData
  decide +kernel

theorem case03lrrlrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) := by
  apply EmptyBox.test case03lrrlrrrData
  decide +kernel

theorem case03lrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) := by
  apply EmptyBox.test case03lrrrData
  decide +kernel

theorem case03r : EmptyBox (config 16 3) (setLo (seed (config 16 3)) 20 21152) := by
  apply EmptyBox.test case03rData
  decide +kernel

theorem case04llllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) := by
  apply EmptyBox.test case04llllllllData
  decide +kernel

theorem case04lllllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) := by
  apply EmptyBox.test case04lllllllrlData
  decide +kernel

theorem case04lllllllrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) 2 24188) 5 15199) := by
  apply EmptyBox.test case04lllllllrrllData
  decide +kernel

theorem case04lllllllrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) 2 24188) 5 15199) := by
  apply EmptyBox.test case04lllllllrrlrData
  decide +kernel

theorem case04lllllllrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) 2 24188) := by
  apply EmptyBox.test case04lllllllrrrData
  decide +kernel

theorem case04llllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) := by
  apply EmptyBox.test case04llllllrData
  decide +kernel

theorem case04lllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) := by
  apply EmptyBox.test case04lllllrData
  decide +kernel

theorem case04llllrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) := by
  apply EmptyBox.test case04llllrlllllData
  decide +kernel

theorem case04llllrllllrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) 4 3786) := by
  apply EmptyBox.test case04llllrllllrllllData
  decide +kernel

theorem case04llllrllllrlllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) 4 3786) 4 7835) := by
  apply EmptyBox.test case04llllrllllrlllrlData
  decide +kernel

theorem case04llllrllllrlllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) 4 3786) 4 7835) := by
  apply EmptyBox.test case04llllrllllrlllrrData
  decide +kernel

theorem case04llllrllllrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) := by
  apply EmptyBox.test case04llllrllllrllrData
  decide +kernel

theorem case04llllrllllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) := by
  apply EmptyBox.test case04llllrllllrlrlData
  decide +kernel

theorem case04llllrllllrlrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) 4 7612) := by
  apply EmptyBox.test case04llllrllllrlrrlData
  decide +kernel

theorem case04llllrllllrlrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) 4 7612) 2 20078) := by
  apply EmptyBox.test case04llllrllllrlrrrlData
  decide +kernel

theorem case04llllrllllrlrrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) 4 7612) 2 20078) := by
  apply EmptyBox.test case04llllrllllrlrrrrData
  decide +kernel

theorem case04llllrllllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) := by
  apply EmptyBox.test case04llllrllllrrData
  decide +kernel

theorem case04llllrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) := by
  apply EmptyBox.test case04llllrlllrData
  decide +kernel

theorem case04llllrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) := by
  apply EmptyBox.test case04llllrllrData
  decide +kernel

theorem case04llllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) := by
  apply EmptyBox.test case04llllrlrlData
  decide +kernel

theorem case04llllrlrrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) 3 21333) := by
  apply EmptyBox.test case04llllrlrrlllllData
  decide +kernel

theorem case04llllrlrrllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) 3 21333) 5 23635) := by
  apply EmptyBox.test case04llllrlrrllllrlData
  decide +kernel

theorem case04llllrlrrllllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) 3 21333) 5 23635) := by
  apply EmptyBox.test case04llllrlrrllllrrData
  decide +kernel

theorem case04llllrlrrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) := by
  apply EmptyBox.test case04llllrlrrlllrData
  decide +kernel

theorem case04llllrlrrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) := by
  apply EmptyBox.test case04llllrlrrllrData
  decide +kernel

theorem case04llllrlrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) := by
  apply EmptyBox.test case04llllrlrrlrData
  decide +kernel

theorem case04llllrlrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) := by
  apply EmptyBox.test case04llllrlrrrData
  decide +kernel

theorem case04llllrrlllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) 4 14041) 5 22859) := by
  apply EmptyBox.test case04llllrrlllllllData
  decide +kernel

theorem case04llllrrllllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) 4 14041) 5 22859) := by
  apply EmptyBox.test case04llllrrllllllrData
  decide +kernel

theorem case04llllrrlllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) 4 14041) := by
  apply EmptyBox.test case04llllrrlllllrData
  decide +kernel

theorem case04llllrrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) := by
  apply EmptyBox.test case04llllrrllllrData
  decide +kernel

theorem case04llllrrlllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) := by
  apply EmptyBox.test case04llllrrlllrllData
  decide +kernel

theorem case04llllrrlllrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 4 12142) := by
  apply EmptyBox.test case04llllrrlllrlrllData
  decide +kernel

theorem case04llllrrlllrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 4 12142) := by
  apply EmptyBox.test case04llllrrlllrlrlrData
  decide +kernel

theorem case04llllrrlllrlrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 19 8981) 4 12243) := by
  apply EmptyBox.test case04llllrrlllrlrrllData
  decide +kernel

theorem case04llllrrlllrlrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 19 8981) 4 12243) := by
  apply EmptyBox.test case04llllrrlllrlrrlrData
  decide +kernel

theorem case04llllrrlllrlrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 19 8981) := by
  apply EmptyBox.test case04llllrrlllrlrrrData
  decide +kernel
