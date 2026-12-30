module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0001

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case01lllrllllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) := by
  apply EmptyBox.test case01lllrllllllData
  decide +kernel

theorem case01lllrlllllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) := by
  apply EmptyBox.test case01lllrlllllrlData
  decide +kernel

theorem case01lllrlllllrrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) 20 9242) 2 24041) := by
  apply EmptyBox.test case01lllrlllllrrlllData
  decide +kernel

theorem case01lllrlllllrrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) 20 9242) 2 24041) := by
  apply EmptyBox.test case01lllrlllllrrllrData
  decide +kernel

theorem case01lllrlllllrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) 20 9242) := by
  apply EmptyBox.test case01lllrlllllrrlrData
  decide +kernel

theorem case01lllrlllllrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) := by
  apply EmptyBox.test case01lllrlllllrrrData
  decide +kernel

theorem case01lllrllllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) := by
  apply EmptyBox.test case01lllrllllrlData
  decide +kernel

theorem case01lllrllllrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) := by
  apply EmptyBox.test case01lllrllllrrllData
  decide +kernel

theorem case01lllrllllrrlrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) := by
  apply EmptyBox.test case01lllrllllrrlrlllData
  decide +kernel

theorem case01lllrllllrrlrllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) 28 45967) 2 24051) := by
  apply EmptyBox.test case01lllrllllrrlrllrllData
  decide +kernel

theorem case01lllrllllrrlrllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) 28 45967) 2 24051) := by
  apply EmptyBox.test case01lllrllllrrlrllrlrData
  decide +kernel

theorem case01lllrllllrrlrllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) 28 45967) := by
  apply EmptyBox.test case01lllrllllrrlrllrrData
  decide +kernel

theorem case01lllrllllrrlrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) := by
  apply EmptyBox.test case01lllrllllrrlrlrData
  decide +kernel

theorem case01lllrllllrrlrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 29 28728) := by
  apply EmptyBox.test case01lllrllllrrlrrlData
  decide +kernel

theorem case01lllrllllrrlrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 29 28728) := by
  apply EmptyBox.test case01lllrllllrrlrrrData
  decide +kernel

theorem case01lllrllllrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) := by
  apply EmptyBox.test case01lllrllllrrrData
  decide +kernel

theorem case01lllrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) := by
  apply EmptyBox.test case01lllrlllrData
  decide +kernel

theorem case01lllrllrlllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 3397) := by
  apply EmptyBox.test case01lllrllrlllllData
  decide +kernel

theorem case01lllrllrllllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 3397) 5 22280) := by
  apply EmptyBox.test case01lllrllrllllrlData
  decide +kernel

theorem case01lllrllrllllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 3397) 5 22280) := by
  apply EmptyBox.test case01lllrllrllllrrData
  decide +kernel

theorem case01lllrllrlllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 6371) := by
  apply EmptyBox.test case01lllrllrlllrlData
  decide +kernel

theorem case01lllrllrlllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 6371) := by
  apply EmptyBox.test case01lllrllrlllrrData
  decide +kernel

theorem case01lllrllrllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29878) := by
  apply EmptyBox.test case01lllrllrllrlData
  decide +kernel

theorem case01lllrllrllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29878) := by
  apply EmptyBox.test case01lllrllrllrrData
  decide +kernel

theorem case01lllrllrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) := by
  apply EmptyBox.test case01lllrllrlrlData
  decide +kernel

theorem case01lllrllrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) := by
  apply EmptyBox.test case01lllrllrlrrData
  decide +kernel

theorem case01lllrllrrllllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) 3 19274) 4 14326) := by
  apply EmptyBox.test case01lllrllrrllllllData
  decide +kernel

theorem case01lllrllrrlllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) 3 19274) 4 14326) := by
  apply EmptyBox.test case01lllrllrrlllllrData
  decide +kernel

theorem case01lllrllrrllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) 3 19274) := by
  apply EmptyBox.test case01lllrllrrllllrData
  decide +kernel

theorem case01lllrllrrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) := by
  apply EmptyBox.test case01lllrllrrlllrData
  decide +kernel

theorem case01lllrllrrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) := by
  apply EmptyBox.test case01lllrllrrllrData
  decide +kernel

theorem case01lllrllrrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 29 28728) := by
  apply EmptyBox.test case01lllrllrrlrlData
  decide +kernel

theorem case01lllrllrrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 29 28728) := by
  apply EmptyBox.test case01lllrllrrlrrData
  decide +kernel

theorem case01lllrllrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) := by
  apply EmptyBox.test case01lllrllrrrData
  decide +kernel

theorem case01lllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) := by
  apply EmptyBox.test case01lllrlrData
  decide +kernel

theorem case01lllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) := by
  apply EmptyBox.test case01lllrrData
  decide +kernel

theorem case01llr : EmptyBox (config 8 1) (setLo (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) := by
  apply EmptyBox.test case01llrData
  decide +kernel

theorem case01lrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) := by
  apply EmptyBox.test case01lrllData
  decide +kernel
