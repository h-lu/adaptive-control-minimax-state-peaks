module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0002

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case03lllllrllrllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) 28 65200) 2 28494) := by
  apply EmptyBox.test case03lllllrllrllllrData
  decide +kernel

theorem case03lllllrllrlllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) 28 65200) := by
  apply EmptyBox.test case03lllllrllrlllrData
  decide +kernel

theorem case03lllllrllrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) := by
  apply EmptyBox.test case03lllllrllrllrData
  decide +kernel

theorem case03lllllrllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) := by
  apply EmptyBox.test case03lllllrllrlrData
  decide +kernel

theorem case03lllllrllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) := by
  apply EmptyBox.test case03lllllrllrrData
  decide +kernel

theorem case03lllllrlrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 29 78704) 20 4541) := by
  apply EmptyBox.test case03lllllrlrllData
  decide +kernel

theorem case03lllllrlrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 29 78704) 20 4541) := by
  apply EmptyBox.test case03lllllrlrlrData
  decide +kernel

theorem case03lllllrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 29 78704) := by
  apply EmptyBox.test case03lllllrlrrData
  decide +kernel

theorem case03lllllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) := by
  apply EmptyBox.test case03lllllrrData
  decide +kernel

theorem case03llllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) := by
  apply EmptyBox.test case03llllrData
  decide +kernel

theorem case03lllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) := by
  apply EmptyBox.test case03lllrData
  decide +kernel

theorem case03llr : EmptyBox (config 16 3) (setLo (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) := by
  apply EmptyBox.test case03llrData
  decide +kernel

theorem case03lrlllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) := by
  apply EmptyBox.test case03lrlllllllData
  decide +kernel

theorem case03lrllllllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 9767) 2 21896) := by
  apply EmptyBox.test case03lrllllllrllData
  decide +kernel

theorem case03lrllllllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 9767) 2 21896) := by
  apply EmptyBox.test case03lrllllllrlrData
  decide +kernel

theorem case03lrllllllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 9767) := by
  apply EmptyBox.test case03lrllllllrrData
  decide +kernel

theorem case03lrlllllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) := by
  apply EmptyBox.test case03lrlllllrlData
  decide +kernel

theorem case03lrlllllrrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) := by
  apply EmptyBox.test case03lrlllllrrlllData
  decide +kernel

theorem case03lrlllllrrllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) 28 61714) 5 28310) := by
  apply EmptyBox.test case03lrlllllrrllrllData
  decide +kernel

theorem case03lrlllllrrllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) 28 61714) 5 28310) := by
  apply EmptyBox.test case03lrlllllrrllrlrData
  decide +kernel

theorem case03lrlllllrrllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) 28 61714) := by
  apply EmptyBox.test case03lrlllllrrllrrData
  decide +kernel

theorem case03lrlllllrrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) := by
  apply EmptyBox.test case03lrlllllrrlrlData
  decide +kernel

theorem case03lrlllllrrlrrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) 5 28512) := by
  apply EmptyBox.test case03lrlllllrrlrrllData
  decide +kernel

theorem case03lrlllllrrlrrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) 5 28512) 29 37154) := by
  apply EmptyBox.test case03lrlllllrrlrrlrlData
  decide +kernel

theorem case03lrlllllrrlrrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) 5 28512) 29 37154) := by
  apply EmptyBox.test case03lrlllllrrlrrlrrData
  decide +kernel

theorem case03lrlllllrrlrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) := by
  apply EmptyBox.test case03lrlllllrrlrrrData
  decide +kernel

theorem case03lrlllllrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) := by
  apply EmptyBox.test case03lrlllllrrrData
  decide +kernel

theorem case03lrllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) := by
  apply EmptyBox.test case03lrllllrData
  decide +kernel

theorem case03lrlllrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) 3 23265) := by
  apply EmptyBox.test case03lrlllrlllData
  decide +kernel

theorem case03lrlllrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) 3 23265) := by
  apply EmptyBox.test case03lrlllrllrData
  decide +kernel

theorem case03lrlllrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) 3 23265) := by
  apply EmptyBox.test case03lrlllrlrlData
  decide +kernel

theorem case03lrlllrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) 3 23265) := by
  apply EmptyBox.test case03lrlllrlrrData
  decide +kernel

theorem case03lrlllrrllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 20 6400) := by
  apply EmptyBox.test case03lrlllrrllllData
  decide +kernel

theorem case03lrlllrrlllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 20 6400) := by
  apply EmptyBox.test case03lrlllrrlllrData
  decide +kernel

theorem case03lrlllrrllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 29 28728) := by
  apply EmptyBox.test case03lrlllrrllrlData
  decide +kernel

theorem case03lrlllrrllrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 29 28728) 2 28777) := by
  apply EmptyBox.test case03lrlllrrllrrlData
  decide +kernel

theorem case03lrlllrrllrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 29 28728) 2 28777) := by
  apply EmptyBox.test case03lrlllrrllrrrData
  decide +kernel

theorem case03lrlllrrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) := by
  apply EmptyBox.test case03lrlllrrlrData
  decide +kernel

theorem case03lrlllrrr : EmptyBox (config 16 3) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) := by
  apply EmptyBox.test case03lrlllrrrData
  decide +kernel

theorem case03lrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) := by
  apply EmptyBox.test case03lrllrData
  decide +kernel

theorem case03lrlrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) 20 14724) 4 10394) := by
  apply EmptyBox.test case03lrlrlllData
  decide +kernel

theorem case03lrlrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) 20 14724) 4 10394) := by
  apply EmptyBox.test case03lrlrllrData
  decide +kernel

theorem case03lrlrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) 20 14724) := by
  apply EmptyBox.test case03lrlrlrData
  decide +kernel

theorem case03lrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) := by
  apply EmptyBox.test case03lrlrrData
  decide +kernel

theorem case03lrrllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) := by
  apply EmptyBox.test case03lrrllllllData
  decide +kernel

theorem case03lrrlllllrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) := by
  apply EmptyBox.test case03lrrlllllrlllData
  decide +kernel

theorem case03lrrlllllrllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) 2 20375) := by
  apply EmptyBox.test case03lrrlllllrllrllData
  decide +kernel

theorem case03lrrlllllrllrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) 2 20375) 2 22051) := by
  apply EmptyBox.test case03lrrlllllrllrlrlData
  decide +kernel

theorem case03lrrlllllrllrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) 2 20375) 2 22051) := by
  apply EmptyBox.test case03lrrlllllrllrlrrData
  decide +kernel

theorem case03lrrlllllrllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) := by
  apply EmptyBox.test case03lrrlllllrllrrData
  decide +kernel

theorem case03lrrlllllrlrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) 20 11764) 5 28138) := by
  apply EmptyBox.test case03lrrlllllrlrlllData
  decide +kernel

theorem case03lrrlllllrlrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) 20 11764) 5 28138) := by
  apply EmptyBox.test case03lrrlllllrlrllrData
  decide +kernel

theorem case03lrrlllllrlrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) 20 11764) := by
  apply EmptyBox.test case03lrrlllllrlrlrData
  decide +kernel
