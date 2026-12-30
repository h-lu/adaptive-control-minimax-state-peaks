module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llll : EmptyBox (config 16 0) (setHi (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) := by
  apply EmptyBox.test case00llllData
  decide +kernel

theorem case00lllrl : EmptyBox (config 16 0) (setHi (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) := by
  apply EmptyBox.test case00lllrlData
  decide +kernel

theorem case00lllrrl : EmptyBox (config 16 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) 5 25552) := by
  apply EmptyBox.test case00lllrrlData
  decide +kernel

theorem case00lllrrrl : EmptyBox (config 16 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) 5 25552) 4 11655) := by
  apply EmptyBox.test case00lllrrrlData
  decide +kernel

theorem case00lllrrrr : EmptyBox (config 16 0) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) 5 25552) 4 11655) := by
  apply EmptyBox.test case00lllrrrrData
  decide +kernel

theorem case00llrl : EmptyBox (config 16 0) (setHi (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) := by
  apply EmptyBox.test case00llrlData
  decide +kernel

theorem case00llrrll : EmptyBox (config 16 0) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) 4 7755) := by
  apply EmptyBox.test case00llrrllData
  decide +kernel

theorem case00llrrlrl : EmptyBox (config 16 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) 4 7755) 5 25342) := by
  apply EmptyBox.test case00llrrlrlData
  decide +kernel

theorem case00llrrlrr : EmptyBox (config 16 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) 4 7755) 5 25342) := by
  apply EmptyBox.test case00llrrlrrData
  decide +kernel

theorem case00llrrr : EmptyBox (config 16 0) (setLo (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) := by
  apply EmptyBox.test case00llrrrData
  decide +kernel

theorem case00lr : EmptyBox (config 16 0) (setLo (setHi (seed (config 16 0)) 4 17192) 29 48790) := by
  apply EmptyBox.test case00lrData
  decide +kernel

theorem case00rl : EmptyBox (config 16 0) (setHi (setLo (seed (config 16 0)) 4 17192) 5 19005) := by
  apply EmptyBox.test case00rlData
  decide +kernel

theorem case00rrlll : EmptyBox (config 16 0) (setHi (setHi (setHi (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) 4 23848) 5 26988) := by
  apply EmptyBox.test case00rrlllData
  decide +kernel

theorem case00rrllr : EmptyBox (config 16 0) (setLo (setHi (setHi (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) 4 23848) 5 26988) := by
  apply EmptyBox.test case00rrllrData
  decide +kernel

theorem case00rrlr : EmptyBox (config 16 0) (setLo (setHi (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) 4 23848) := by
  apply EmptyBox.test case00rrlrData
  decide +kernel

theorem case00rrr : EmptyBox (config 16 0) (setLo (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) := by
  apply EmptyBox.test case00rrrData
  decide +kernel

theorem case01llllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) := by
  apply EmptyBox.test case01llllllData
  decide +kernel

theorem case01lllllrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) 5 8241) := by
  apply EmptyBox.test case01lllllrlllData
  decide +kernel

theorem case01lllllrllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) 5 8241) 5 12570) := by
  apply EmptyBox.test case01lllllrllrlData
  decide +kernel

theorem case01lllllrllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) 5 8241) 5 12570) := by
  apply EmptyBox.test case01lllllrllrrData
  decide +kernel

theorem case01lllllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) := by
  apply EmptyBox.test case01lllllrlrData
  decide +kernel

theorem case01lllllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) := by
  apply EmptyBox.test case01lllllrrData
  decide +kernel

theorem case01llllrlllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) := by
  apply EmptyBox.test case01llllrlllllData
  decide +kernel

theorem case01llllrllllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) := by
  apply EmptyBox.test case01llllrllllrlData
  decide +kernel

theorem case01llllrllllrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) 3 20376) 4 14375) := by
  apply EmptyBox.test case01llllrllllrrllData
  decide +kernel

theorem case01llllrllllrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) 3 20376) 4 14375) := by
  apply EmptyBox.test case01llllrllllrrlrData
  decide +kernel

theorem case01llllrllllrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) 3 20376) := by
  apply EmptyBox.test case01llllrllllrrrData
  decide +kernel

theorem case01llllrlllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) := by
  apply EmptyBox.test case01llllrlllrData
  decide +kernel

theorem case01llllrllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) := by
  apply EmptyBox.test case01llllrllrlData
  decide +kernel

theorem case01llllrllrrllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) 2 21896) := by
  apply EmptyBox.test case01llllrllrrllllData
  decide +kernel

theorem case01llllrllrrlllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) 2 21896) 5 27627) := by
  apply EmptyBox.test case01llllrllrrlllrlData
  decide +kernel

theorem case01llllrllrrlllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) 2 21896) 5 27627) := by
  apply EmptyBox.test case01llllrllrrlllrrData
  decide +kernel

theorem case01llllrllrrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) := by
  apply EmptyBox.test case01llllrllrrllrData
  decide +kernel

theorem case01llllrllrrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) := by
  apply EmptyBox.test case01llllrllrrlrlData
  decide +kernel

theorem case01llllrllrrlrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) := by
  apply EmptyBox.test case01llllrllrrlrrlData
  decide +kernel

theorem case01llllrllrrlrrrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) 19 12623) 2 23140) := by
  apply EmptyBox.test case01llllrllrrlrrrlllData
  decide +kernel

theorem case01llllrllrrlrrrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) 19 12623) 2 23140) := by
  apply EmptyBox.test case01llllrllrrlrrrllrData
  decide +kernel

theorem case01llllrllrrlrrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) 19 12623) := by
  apply EmptyBox.test case01llllrllrrlrrrlrData
  decide +kernel

theorem case01llllrllrrlrrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) := by
  apply EmptyBox.test case01llllrllrrlrrrrData
  decide +kernel

theorem case01llllrllrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) := by
  apply EmptyBox.test case01llllrllrrrData
  decide +kernel

theorem case01llllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) := by
  apply EmptyBox.test case01llllrlrData
  decide +kernel

theorem case01llllrrlllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) := by
  apply EmptyBox.test case01llllrrlllllData
  decide +kernel

theorem case01llllrrllllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) 5 21617) 2 29639) := by
  apply EmptyBox.test case01llllrrllllrllData
  decide +kernel

theorem case01llllrrllllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) 5 21617) 2 29639) := by
  apply EmptyBox.test case01llllrrllllrlrData
  decide +kernel
