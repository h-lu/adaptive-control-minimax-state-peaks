module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0028

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case09rllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (seed (config 20 9)) 5 19005) 4 20793) 20 23159) 29 48790) 4 6972) 20 16508) 4 14988) := by
  apply EmptyBox.test case09rllrrlrData
  decide +kernel

theorem case09rllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 20 9)) 5 19005) 4 20793) 20 23159) 29 48790) 4 6972) 20 16508) := by
  apply EmptyBox.test case09rllrrrData
  decide +kernel

theorem case09rlr : EmptyBox (config 20 9) (setLo (setHi (setLo (seed (config 20 9)) 5 19005) 4 20793) 20 23159) := by
  apply EmptyBox.test case09rlrData
  decide +kernel

theorem case09rr : EmptyBox (config 20 9) (setLo (setLo (seed (config 20 9)) 5 19005) 4 20793) := by
  apply EmptyBox.test case09rrData
  decide +kernel

theorem case16lllllllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 5121) := by
  apply EmptyBox.test case16lllllllllData
  decide +kernel

theorem case16llllllllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 5121) := by
  apply EmptyBox.test case16llllllllrData
  decide +kernel

theorem case16lllllllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 3320) := by
  apply EmptyBox.test case16lllllllrlData
  decide +kernel

theorem case16lllllllrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 3320) 3 27761) 2 5512) := by
  apply EmptyBox.test case16lllllllrrllData
  decide +kernel

theorem case16lllllllrrlrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 3320) 3 27761) 2 5512) 5 7788) := by
  apply EmptyBox.test case16lllllllrrlrlData
  decide +kernel

theorem case16lllllllrrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 3320) 3 27761) 2 5512) 5 7788) := by
  apply EmptyBox.test case16lllllllrrlrrData
  decide +kernel

theorem case16lllllllrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 3320) 3 27761) := by
  apply EmptyBox.test case16lllllllrrrData
  decide +kernel

theorem case16llllllrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) := by
  apply EmptyBox.test case16llllllrllData
  decide +kernel

theorem case16llllllrlrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) := by
  apply EmptyBox.test case16llllllrlrlllData
  decide +kernel

theorem case16llllllrlrllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) 5 9078) := by
  apply EmptyBox.test case16llllllrlrllrlData
  decide +kernel

theorem case16llllllrlrllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) 20 5883) 3 25887) 4 3708) 5 9078) := by
  apply EmptyBox.test case16llllllrlrllrrData
  decide +kernel

theorem case16llllllrlrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) 20 5883) 3 25887) := by
  apply EmptyBox.test case16llllllrlrlrData
  decide +kernel

theorem case16llllllrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 5 6393) 20 5883) := by
  apply EmptyBox.test case16llllllrlrrData
  decide +kernel

theorem case16llllllrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) := by
  apply EmptyBox.test case16llllllrrllData
  decide +kernel

theorem case16llllllrrlrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) := by
  apply EmptyBox.test case16llllllrrlrlllData
  decide +kernel

theorem case16llllllrrlrllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) := by
  apply EmptyBox.test case16llllllrrlrllrlData
  decide +kernel

theorem case16llllllrrlrllrrllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 90970) 2 13494) := by
  apply EmptyBox.test case16llllllrrlrllrrllllData
  decide +kernel

theorem case16llllllrrlrllrrlllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 90970) 2 13494) := by
  apply EmptyBox.test case16llllllrrlrllrrlllrData
  decide +kernel

theorem case16llllllrrlrllrrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 90970) := by
  apply EmptyBox.test case16llllllrrlrllrrllrData
  decide +kernel

theorem case16llllllrrlrllrrlrllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 89578) 19 5921) 2 12393) 2 11179) := by
  apply EmptyBox.test case16llllllrrlrllrrlrllllData
  decide +kernel

theorem case16llllllrrlrllrrlrlllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 89578) 19 5921) 2 12393) 2 11179) := by
  apply EmptyBox.test case16llllllrrlrllrrlrlllrData
  decide +kernel

theorem case16llllllrrlrllrrlrllr : EmptyBox (config 20 16) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 89578) 19 5921) 2 12393) := by
  apply EmptyBox.test case16llllllrrlrllrrlrllrData
  decide +kernel

theorem case16llllllrrlrllrrlrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 89578) 19 5921) := by
  apply EmptyBox.test case16llllllrrlrllrrlrlrData
  decide +kernel

theorem case16llllllrrlrllrrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) 4 9466) 28 89578) := by
  apply EmptyBox.test case16llllllrrlrllrrlrrData
  decide +kernel

theorem case16llllllrrlrllrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) 5 7927) 4 8338) 11 19267) := by
  apply EmptyBox.test case16llllllrrlrllrrrData
  decide +kernel

theorem case16llllllrrlrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 20 4537) := by
  apply EmptyBox.test case16llllllrrlrlrData
  decide +kernel

theorem case16llllllrrlrrl : EmptyBox (config 20 16) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 5 6322) := by
  apply EmptyBox.test case16llllllrrlrrlData
  decide +kernel

theorem case16llllllrrlrrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 5 6322) 20 4926) 4 8519) := by
  apply EmptyBox.test case16llllllrrlrrrllData
  decide +kernel

theorem case16llllllrrlrrrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 5 6322) 20 4926) 4 8519) := by
  apply EmptyBox.test case16llllllrrlrrrlrData
  decide +kernel

theorem case16llllllrrlrrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) 5 3651) 3 21074) 5 6322) 20 4926) := by
  apply EmptyBox.test case16llllllrrlrrrrData
  decide +kernel

theorem case16llllllrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 2 9503) 4 6393) 3 27550) := by
  apply EmptyBox.test case16llllllrrrData
  decide +kernel

theorem case16lllllrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) := by
  apply EmptyBox.test case16lllllrlllData
  decide +kernel

theorem case16lllllrllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) 2 6519) := by
  apply EmptyBox.test case16lllllrllrlData
  decide +kernel

theorem case16lllllrllrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) 2 6519) 29 37154) 2 9478) := by
  apply EmptyBox.test case16lllllrllrrllData
  decide +kernel

theorem case16lllllrllrrlrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) 2 6519) 29 37154) 2 9478) 3 25887) := by
  apply EmptyBox.test case16lllllrllrrlrlData
  decide +kernel

theorem case16lllllrllrrlrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) 2 6519) 29 37154) 2 9478) 3 25887) := by
  apply EmptyBox.test case16lllllrllrrlrrData
  decide +kernel

theorem case16lllllrllrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 29 28728) 2 6519) 29 37154) := by
  apply EmptyBox.test case16lllllrllrrrData
  decide +kernel

theorem case16lllllrlrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 3 24727) 2 9503) := by
  apply EmptyBox.test case16lllllrlrllData
  decide +kernel

theorem case16lllllrlrlrllll : EmptyBox (config 20 16) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 3 24727) 2 9503) 5 15653) 20 7163) 4 8740) 29 28728) := by
  apply EmptyBox.test case16lllllrlrlrllllData
  decide +kernel

theorem case16lllllrlrlrlllrl : EmptyBox (config 20 16) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 3 24727) 2 9503) 5 15653) 20 7163) 4 8740) 29 28728) 2 13494) := by
  apply EmptyBox.test case16lllllrlrlrlllrlData
  decide +kernel

theorem case16lllllrlrlrlllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 3 24727) 2 9503) 5 15653) 20 7163) 4 8740) 29 28728) 2 13494) := by
  apply EmptyBox.test case16lllllrlrlrlllrrData
  decide +kernel

theorem case16lllllrlrlrllrlll : EmptyBox (config 20 16) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 16)) 4 19005) 20 20546) 29 48790) 5 19005) 4 11023) 5 11023) 20 10799) 4 6393) 3 24727) 2 9503) 5 15653) 20 7163) 4 8740) 2 13494) 3 21223) 20 3305) := by
  apply EmptyBox.test case16lllllrlrlrllrlllData
  decide +kernel
