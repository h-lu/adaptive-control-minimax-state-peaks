module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0014

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case09lllllllrllrllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) 2 23265) 29 52725) 3 5512) 4 9078) := by
  apply EmptyBox.test case09lllllllrllrllrrData
  decide +kernel

theorem case09lllllllrllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) 2 23265) 29 52725) := by
  apply EmptyBox.test case09lllllllrllrlrData
  decide +kernel

theorem case09lllllllrllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) 29 35314) 2 23265) := by
  apply EmptyBox.test case09lllllllrllrrData
  decide +kernel

theorem case09lllllllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5169) := by
  apply EmptyBox.test case09lllllllrlrData
  decide +kernel

theorem case09lllllllrrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5568) 2 23265) 19 8365) 2 19274) := by
  apply EmptyBox.test case09lllllllrrllllData
  decide +kernel

theorem case09lllllllrrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5568) 2 23265) 19 8365) 2 19274) := by
  apply EmptyBox.test case09lllllllrrlllrData
  decide +kernel

theorem case09lllllllrrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5568) 2 23265) 19 8365) := by
  apply EmptyBox.test case09lllllllrrllrData
  decide +kernel

theorem case09lllllllrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5568) 2 23265) := by
  apply EmptyBox.test case09lllllllrrlrData
  decide +kernel

theorem case09lllllllrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) 4 6393) 5 5460) 20 5568) := by
  apply EmptyBox.test case09lllllllrrrData
  decide +kernel

theorem case09llllllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 11302) := by
  apply EmptyBox.test case09llllllrData
  decide +kernel

theorem case09lllllrllllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) := by
  apply EmptyBox.test case09lllllrllllllData
  decide +kernel

theorem case09lllllrlllllrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) 4 13708) 2 23052) 20 5912) 5 7776) := by
  apply EmptyBox.test case09lllllrlllllrllllData
  decide +kernel

theorem case09lllllrlllllrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) 4 13708) 2 23052) 20 5912) 5 7776) := by
  apply EmptyBox.test case09lllllrlllllrlllrData
  decide +kernel

theorem case09lllllrlllllrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) 4 13708) 2 23052) 20 5912) := by
  apply EmptyBox.test case09lllllrlllllrllrData
  decide +kernel

theorem case09lllllrlllllrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) 4 13708) 2 23052) := by
  apply EmptyBox.test case09lllllrlllllrlrData
  decide +kernel

theorem case09lllllrlllllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 5 5476) 4 13708) := by
  apply EmptyBox.test case09lllllrlllllrrData
  decide +kernel

theorem case09lllllrllllrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) 29 11751) := by
  apply EmptyBox.test case09lllllrllllrllData
  decide +kernel

theorem case09lllllrllllrlrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) 29 11751) 5 5476) := by
  apply EmptyBox.test case09lllllrllllrlrlData
  decide +kernel

theorem case09lllllrllllrlrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) 29 11751) 5 5476) 4 17597) 5 7776) := by
  apply EmptyBox.test case09lllllrllllrlrrllData
  decide +kernel

theorem case09lllllrllllrlrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) 29 11751) 5 5476) 4 17597) 5 7776) := by
  apply EmptyBox.test case09lllllrllllrlrrlrData
  decide +kernel

theorem case09lllllrllllrlrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) 29 11751) 5 5476) 4 17597) := by
  apply EmptyBox.test case09lllllrllllrlrrrData
  decide +kernel

theorem case09lllllrllllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) 4 15653) 2 22372) := by
  apply EmptyBox.test case09lllllrllllrrData
  decide +kernel

theorem case09lllllrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 25843) := by
  apply EmptyBox.test case09lllllrlllrData
  decide +kernel

theorem case09lllllrllrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 51972) 2 19274) := by
  apply EmptyBox.test case09lllllrllrllllData
  decide +kernel

theorem case09lllllrllrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 51972) 2 19274) := by
  apply EmptyBox.test case09lllllrllrlllrData
  decide +kernel

theorem case09lllllrllrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 51972) := by
  apply EmptyBox.test case09lllllrllrllrData
  decide +kernel

theorem case09lllllrllrlrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) := by
  apply EmptyBox.test case09lllllrllrlrllData
  decide +kernel

theorem case09lllllrllrlrlrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 28 85251) := by
  apply EmptyBox.test case09lllllrllrlrlrlllData
  decide +kernel

theorem case09lllllrllrlrlrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 28 85251) := by
  apply EmptyBox.test case09lllllrllrlrlrllrData
  decide +kernel

theorem case09lllllrllrlrlrlrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 20 6084) 2 19274) 3 7827) := by
  apply EmptyBox.test case09lllllrllrlrlrlrlllData
  decide +kernel

theorem case09lllllrllrlrlrlrllrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 20 6084) 2 19274) 3 7827) 5 7521) := by
  apply EmptyBox.test case09lllllrllrlrlrlrllrlData
  decide +kernel

theorem case09lllllrllrlrlrlrllrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 20 6084) 2 19274) 3 7827) 5 7521) := by
  apply EmptyBox.test case09lllllrllrlrlrlrllrrData
  decide +kernel

theorem case09lllllrllrlrlrlrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 20 6084) 2 19274) := by
  apply EmptyBox.test case09lllllrllrlrlrlrlrData
  decide +kernel

theorem case09lllllrllrlrlrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 4 13708) 20 6084) := by
  apply EmptyBox.test case09lllllrllrlrlrlrrData
  decide +kernel

theorem case09lllllrllrlrlrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 29 42746) := by
  apply EmptyBox.test case09lllllrllrlrlrrllData
  decide +kernel

theorem case09lllllrllrlrlrrlrlll : EmptyBox (config 12 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 29 42746) 2 19274) 20 6222) 3 7827) := by
  apply EmptyBox.test case09lllllrllrlrlrrlrlllData
  decide +kernel

theorem case09lllllrllrlrlrrlrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 29 42746) 2 19274) 20 6222) 3 7827) := by
  apply EmptyBox.test case09lllllrllrlrlrrlrllrData
  decide +kernel

theorem case09lllllrllrlrlrrlrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 29 42746) 2 19274) 20 6222) := by
  apply EmptyBox.test case09lllllrllrlrlrrlrlrData
  decide +kernel

theorem case09lllllrllrlrlrrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 29 42746) 2 19274) := by
  apply EmptyBox.test case09lllllrllrlrlrrlrrData
  decide +kernel

theorem case09lllllrllrlrlrrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42024) := by
  apply EmptyBox.test case09lllllrllrlrlrrrllData
  decide +kernel

theorem case09lllllrllrlrlrrrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42024) := by
  apply EmptyBox.test case09lllllrllrlrlrrrlrData
  decide +kernel

theorem case09lllllrllrlrlrrrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrllData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrl : EmptyBox (config 12 9) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrlData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrll : EmptyBox (config 12 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrllData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrlrllll : EmptyBox (config 12 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) 25 16386) 2 18354) 20 5829) 3 8553) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrlrllllData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrlrlllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) 25 16386) 2 18354) 20 5829) 3 8553) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrlrlllrData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrlrllr : EmptyBox (config 12 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) 25 16386) 2 18354) 20 5829) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrlrllrData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrlrlr : EmptyBox (config 12 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) 25 16386) 2 18354) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrlrlrData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrlrr : EmptyBox (config 12 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) 25 13686) 25 16386) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrlrrData
  decide +kernel

theorem case09lllllrllrlrlrrrrlrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 20 3072) 3 7545) 2 21075) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrlrrrData
  decide +kernel

theorem case09lllllrllrlrlrrrrrl : EmptyBox (config 12 9) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 2 19274) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrrlData
  decide +kernel

theorem case09lllllrllrlrlrrrrrr : EmptyBox (config 12 9) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 12 9)) 4 19005) 20 17675) 5 19005) 3 9503) 29 63507) 4 11023) 5 9441) 20 8982) 29 37264) 2 23265) 3 5512) 29 48286) 5 5476) 4 15653) 5 7776) 4 17597) 29 42776) 2 19274) := by
  apply EmptyBox.test case09lllllrllrlrlrrrrrrData
  decide +kernel
