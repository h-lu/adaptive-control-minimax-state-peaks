module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0013

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case01llllrlllrllrlrl : EmptyBox (config 12 1) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) 5 11023) 29 79638) 5 15653) 29 46620) 28 65580) 4 5100) 2 28074) := by
  apply EmptyBox.test case01llllrlllrllrlrlData
  decide +kernel

theorem case01llllrlllrllrlrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) 5 11023) 29 79638) 5 15653) 29 46620) 28 65580) 4 5100) 2 28074) := by
  apply EmptyBox.test case01llllrlllrllrlrrData
  decide +kernel

theorem case01llllrlllrllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) 5 11023) 29 79638) 5 15653) 29 46620) 28 65580) := by
  apply EmptyBox.test case01llllrlllrllrrData
  decide +kernel

theorem case01llllrlllrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) 5 11023) 29 79638) 5 15653) := by
  apply EmptyBox.test case01llllrlllrlrData
  decide +kernel

theorem case01llllrlllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) 5 11023) 29 79638) := by
  apply EmptyBox.test case01llllrlllrrData
  decide +kernel

theorem case01llllrllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) 3 23265) := by
  apply EmptyBox.test case01llllrllrData
  decide +kernel

theorem case01llllrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 20 6351) := by
  apply EmptyBox.test case01llllrlrData
  decide +kernel

theorem case01llllrrlll : EmptyBox (config 12 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) := by
  apply EmptyBox.test case01llllrrlllData
  decide +kernel

theorem case01llllrrllrlll : EmptyBox (config 12 1) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) := by
  apply EmptyBox.test case01llllrrllrlllData
  decide +kernel

theorem case01llllrrllrllrlllllll : EmptyBox (config 12 1) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) 28 57137) 2 28074) 20 5817) 5 15653) := by
  apply EmptyBox.test case01llllrrllrllrlllllllData
  decide +kernel

theorem case01llllrrllrllrllllllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) 28 57137) 2 28074) 20 5817) 5 15653) := by
  apply EmptyBox.test case01llllrrllrllrllllllrData
  decide +kernel

theorem case01llllrrllrllrlllllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) 28 57137) 2 28074) 20 5817) := by
  apply EmptyBox.test case01llllrrllrllrlllllrData
  decide +kernel

theorem case01llllrrllrllrllllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) 28 57137) 2 28074) := by
  apply EmptyBox.test case01llllrrllrllrllllrData
  decide +kernel

theorem case01llllrrllrllrlllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) 28 57137) := by
  apply EmptyBox.test case01llllrrllrllrlllrData
  decide +kernel

theorem case01llllrrllrllrllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) 4 11769) := by
  apply EmptyBox.test case01llllrrllrllrllrData
  decide +kernel

theorem case01llllrrllrllrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) 3 21198) := by
  apply EmptyBox.test case01llllrrllrllrlrData
  decide +kernel

theorem case01llllrrllrllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) 29 41893) 29 62899) := by
  apply EmptyBox.test case01llllrrllrllrrData
  decide +kernel

theorem case01llllrrllrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) 4 15878) := by
  apply EmptyBox.test case01llllrrllrlrData
  decide +kernel

theorem case01llllrrllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) 5 11023) 3 25942) := by
  apply EmptyBox.test case01llllrrllrrData
  decide +kernel

theorem case01llllrrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) 20 8501) := by
  apply EmptyBox.test case01llllrrlrData
  decide +kernel

theorem case01llllrrr : EmptyBox (config 12 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) 2 24675) 4 8793) 29 71488) := by
  apply EmptyBox.test case01llllrrrData
  decide +kernel

theorem case01lllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 11 22578) := by
  apply EmptyBox.test case01lllrData
  decide +kernel

theorem case01llrlllll : EmptyBox (config 12 1) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) := by
  apply EmptyBox.test case01llrlllllData
  decide +kernel

theorem case01llrllllrll : EmptyBox (config 12 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) 4 14612) 2 21896) := by
  apply EmptyBox.test case01llrllllrllData
  decide +kernel

theorem case01llrllllrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) 4 14612) 2 21896) := by
  apply EmptyBox.test case01llrllllrlrData
  decide +kernel

theorem case01llrllllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) 4 14612) := by
  apply EmptyBox.test case01llrllllrrData
  decide +kernel

theorem case01llrlllrl : EmptyBox (config 12 1) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) := by
  apply EmptyBox.test case01llrlllrlData
  decide +kernel

theorem case01llrlllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) 5 25102) 4 11023) := by
  apply EmptyBox.test case01llrlllrrData
  decide +kernel

theorem case01llrllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 3 25889) := by
  apply EmptyBox.test case01llrllrData
  decide +kernel

theorem case01llrlrllll : EmptyBox (config 12 1) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) 4 7386) := by
  apply EmptyBox.test case01llrlrllllData
  decide +kernel

theorem case01llrlrlllrl : EmptyBox (config 12 1) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) 4 7386) 2 29200) := by
  apply EmptyBox.test case01llrlrlllrlData
  decide +kernel

theorem case01llrlrlllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) 4 7386) 2 29200) := by
  apply EmptyBox.test case01llrlrlllrrData
  decide +kernel

theorem case01llrlrllrl : EmptyBox (config 12 1) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) 2 29878) := by
  apply EmptyBox.test case01llrlrllrlData
  decide +kernel

theorem case01llrlrllrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) 2 29878) := by
  apply EmptyBox.test case01llrlrllrrData
  decide +kernel

theorem case01llrlrlrl : EmptyBox (config 12 1) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) := by
  apply EmptyBox.test case01llrlrlrlData
  decide +kernel

theorem case01llrlrlrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) 5 26679) 3 23265) := by
  apply EmptyBox.test case01llrlrlrrData
  decide +kernel

theorem case01llrlrr : EmptyBox (config 12 1) (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 2 25887) 4 12735) := by
  apply EmptyBox.test case01llrlrrData
  decide +kernel

theorem case01llrrlll : EmptyBox (config 12 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 29 79797) 4 11023) 2 25887) := by
  apply EmptyBox.test case01llrrlllData
  decide +kernel

theorem case01llrrllr : EmptyBox (config 12 1) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 29 79797) 4 11023) 2 25887) := by
  apply EmptyBox.test case01llrrllrData
  decide +kernel

theorem case01llrrlr : EmptyBox (config 12 1) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 29 79797) 4 11023) := by
  apply EmptyBox.test case01llrrlrData
  decide +kernel

theorem case01llrrr : EmptyBox (config 12 1) (setLo (setLo (setLo (setHi (setHi (seed (config 12 1)) 4 19005) 20 15374) 5 19005) 29 48790) 29 79797) := by
  apply EmptyBox.test case01llrrrData
  decide +kernel

theorem case01lr : EmptyBox (config 12 1) (setLo (setHi (seed (config 12 1)) 4 19005) 20 15374) := by
  apply EmptyBox.test case01lrData
  decide +kernel

theorem case01r : EmptyBox (config 12 1) (setLo (seed (config 12 1)) 4 19005) := by
  apply EmptyBox.test case01rData
  decide +kernel

theorem case09llllllllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 6259) 2 23265) := by
  apply EmptyBox.test case09llllllllllData
  decide +kernel

theorem case09lllllllllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 6259) 2 23265) := by
  apply EmptyBox.test case09lllllllllrData
  decide +kernel

theorem case09llllllllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 6259) := by
  apply EmptyBox.test case09llllllllrData
  decide +kernel

theorem case09lllllllrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) := by
  apply EmptyBox.test case09lllllllrlllData
  decide +kernel

theorem case09lllllllrllrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) 2 23265) 29 52725) 3 5512) := by
  apply EmptyBox.test case09lllllllrllrlllData
  decide +kernel

theorem case09lllllllrllrllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) 2 23265) 29 52725) 3 5512) 4 9078) := by
  apply EmptyBox.test case09lllllllrllrllrlData
  decide +kernel
