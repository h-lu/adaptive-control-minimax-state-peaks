module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R14.Data0007

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case28lrrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) 20 14060) 5 8987) := by
  apply EmptyBox.test case28lrrllrData
  decide +kernel

theorem case28lrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) 20 14060) := by
  apply EmptyBox.test case28lrrlrData
  decide +kernel

theorem case28lrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) := by
  apply EmptyBox.test case28lrrrData
  decide +kernel

theorem case28r : EmptyBox (config 14 28) (setLo (seed (config 14 28)) 5 15494) := by
  apply EmptyBox.test case28rData
  decide +kernel

theorem case32llllllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 2 21896) := by
  apply EmptyBox.test case32llllllllData
  decide +kernel

theorem case32lllllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 2 21896) := by
  apply EmptyBox.test case32lllllllrData
  decide +kernel

theorem case32llllllrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) := by
  apply EmptyBox.test case32llllllrllData
  decide +kernel

theorem case32llllllrlrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 24012) 2 21896) := by
  apply EmptyBox.test case32llllllrlrllData
  decide +kernel

theorem case32llllllrlrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 24012) 2 21896) := by
  apply EmptyBox.test case32llllllrlrlrData
  decide +kernel

theorem case32llllllrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 24012) := by
  apply EmptyBox.test case32llllllrlrrData
  decide +kernel

theorem case32llllllrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) := by
  apply EmptyBox.test case32llllllrrlData
  decide +kernel

theorem case32llllllrrrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) 2 21163) := by
  apply EmptyBox.test case32llllllrrrllData
  decide +kernel

theorem case32llllllrrrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) 2 21163) 1 7546) := by
  apply EmptyBox.test case32llllllrrrlrlData
  decide +kernel

theorem case32llllllrrrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) 2 21163) 1 7546) := by
  apply EmptyBox.test case32llllllrrrlrrData
  decide +kernel

theorem case32llllllrrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) := by
  apply EmptyBox.test case32llllllrrrrData
  decide +kernel

theorem case32lllllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) := by
  apply EmptyBox.test case32lllllrlData
  decide +kernel

theorem case32lllllrrlll : EmptyBox (config 14 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) 29 28728) := by
  apply EmptyBox.test case32lllllrrlllData
  decide +kernel

theorem case32lllllrrllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) 29 28728) 5 8946) := by
  apply EmptyBox.test case32lllllrrllrlData
  decide +kernel

theorem case32lllllrrllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) 29 28728) 5 8946) := by
  apply EmptyBox.test case32lllllrrllrrData
  decide +kernel

theorem case32lllllrrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) := by
  apply EmptyBox.test case32lllllrrlrData
  decide +kernel

theorem case32lllllrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) := by
  apply EmptyBox.test case32lllllrrrData
  decide +kernel

theorem case32llllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) := by
  apply EmptyBox.test case32llllrData
  decide +kernel

theorem case32lllrlll : EmptyBox (config 14 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) := by
  apply EmptyBox.test case32lllrlllData
  decide +kernel

theorem case32lllrllrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 29 37154) := by
  apply EmptyBox.test case32lllrllrllData
  decide +kernel

theorem case32lllrllrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 29 37154) 3 23265) := by
  apply EmptyBox.test case32lllrllrlrlData
  decide +kernel

theorem case32lllrllrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 29 37154) 3 23265) := by
  apply EmptyBox.test case32lllrllrlrrData
  decide +kernel

theorem case32lllrllrrllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 5 15653) 29 40253) := by
  apply EmptyBox.test case32lllrllrrllllData
  decide +kernel

theorem case32lllrllrrlllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 5 15653) 29 40253) := by
  apply EmptyBox.test case32lllrllrrlllrData
  decide +kernel

theorem case32lllrllrrllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 5 15653) := by
  apply EmptyBox.test case32lllrllrrllrData
  decide +kernel

theorem case32lllrllrrlrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 29 37154) 5 15653) := by
  apply EmptyBox.test case32lllrllrrlrllData
  decide +kernel

theorem case32lllrllrrlrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 29 37154) 5 15653) := by
  apply EmptyBox.test case32lllrllrrlrlrData
  decide +kernel

theorem case32lllrllrrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 29 37154) := by
  apply EmptyBox.test case32lllrllrrlrrData
  decide +kernel

theorem case32lllrllrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 5 14844) := by
  apply EmptyBox.test case32lllrllrrrlData
  decide +kernel

theorem case32lllrllrrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 5 14844) := by
  apply EmptyBox.test case32lllrllrrrrData
  decide +kernel

theorem case32lllrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) := by
  apply EmptyBox.test case32lllrlrlData
  decide +kernel
