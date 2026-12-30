module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R18.Data0002

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R18

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case02lllrlllrll : EmptyBox (config 18 2) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 4 4251) 20 9793) 29 28728) := by
  apply EmptyBox.test case02lllrlllrllData
  decide +kernel

theorem case02lllrlllrlrl : EmptyBox (config 18 2) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 4 4251) 20 9793) 29 28728) 5 23635) := by
  apply EmptyBox.test case02lllrlllrlrlData
  decide +kernel

theorem case02lllrlllrlrr : EmptyBox (config 18 2) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 4 4251) 20 9793) 29 28728) 5 23635) := by
  apply EmptyBox.test case02lllrlllrlrrData
  decide +kernel

theorem case02lllrlllrr : EmptyBox (config 18 2) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 4 4251) 20 9793) := by
  apply EmptyBox.test case02lllrlllrrData
  decide +kernel

theorem case02lllrllrlll : EmptyBox (config 18 2) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 20 12370) 28 94109) 29 27370) := by
  apply EmptyBox.test case02lllrllrlllData
  decide +kernel

theorem case02lllrllrllrl : EmptyBox (config 18 2) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 20 12370) 28 94109) 29 27370) 4 3959) := by
  apply EmptyBox.test case02lllrllrllrlData
  decide +kernel

theorem case02lllrllrllrr : EmptyBox (config 18 2) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 20 12370) 28 94109) 29 27370) 4 3959) := by
  apply EmptyBox.test case02lllrllrllrrData
  decide +kernel

theorem case02lllrllrlr : EmptyBox (config 18 2) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 20 12370) 28 94109) := by
  apply EmptyBox.test case02lllrllrlrData
  decide +kernel

theorem case02lllrllrr : EmptyBox (config 18 2) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 5 26988) 20 12370) := by
  apply EmptyBox.test case02lllrllrrData
  decide +kernel

theorem case02lllrlrl : EmptyBox (config 18 2) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 29 15932) := by
  apply EmptyBox.test case02lllrlrlData
  decide +kernel

theorem case02lllrlrrl : EmptyBox (config 18 2) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 29 15932) 20 5338) := by
  apply EmptyBox.test case02lllrlrrlData
  decide +kernel

theorem case02lllrlrrrl : EmptyBox (config 18 2) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 29 15932) 20 5338) 5 26988) := by
  apply EmptyBox.test case02lllrlrrrlData
  decide +kernel

theorem case02lllrlrrrr : EmptyBox (config 18 2) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) 4 7982) 29 15932) 20 5338) 5 26988) := by
  apply EmptyBox.test case02lllrlrrrrData
  decide +kernel

theorem case02lllrr : EmptyBox (config 18 2) (setLo (setLo (setHi (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) 5 19005) 29 48790) := by
  apply EmptyBox.test case02lllrrData
  decide +kernel

theorem case02llr : EmptyBox (config 18 2) (setLo (setHi (setHi (seed (config 18 2)) 20 22579) 4 19005) 20 16783) := by
  apply EmptyBox.test case02llrData
  decide +kernel

theorem case02lr : EmptyBox (config 18 2) (setLo (setHi (seed (config 18 2)) 20 22579) 4 19005) := by
  apply EmptyBox.test case02lrData
  decide +kernel

theorem case02r : EmptyBox (config 18 2) (setLo (seed (config 18 2)) 20 22579) := by
  apply EmptyBox.test case02rData
  decide +kernel

theorem case10lllllllllllllll : EmptyBox (config 18 10) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 2 25887) 28 58641) := by
  apply EmptyBox.test case10lllllllllllllllData
  decide +kernel

theorem case10llllllllllllllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 2 25887) 28 58641) := by
  apply EmptyBox.test case10llllllllllllllrData
  decide +kernel

theorem case10lllllllllllllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 2 25887) := by
  apply EmptyBox.test case10lllllllllllllrData
  decide +kernel

theorem case10llllllllllllrl : EmptyBox (config 18 10) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) := by
  apply EmptyBox.test case10llllllllllllrlData
  decide +kernel

theorem case10llllllllllllrrlllll : EmptyBox (config 18 10) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) 2 25350) 28 98229) 1 23803) := by
  apply EmptyBox.test case10llllllllllllrrlllllData
  decide +kernel

theorem case10llllllllllllrrllllrl : EmptyBox (config 18 10) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) 2 25350) 28 98229) 1 23803) 5 3708) := by
  apply EmptyBox.test case10llllllllllllrrllllrlData
  decide +kernel

theorem case10llllllllllllrrllllrr : EmptyBox (config 18 10) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) 2 25350) 28 98229) 1 23803) 5 3708) := by
  apply EmptyBox.test case10llllllllllllrrllllrrData
  decide +kernel

theorem case10llllllllllllrrlllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) 2 25350) 28 98229) := by
  apply EmptyBox.test case10llllllllllllrrlllrData
  decide +kernel

theorem case10llllllllllllrrllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) 2 25350) := by
  apply EmptyBox.test case10llllllllllllrrllrData
  decide +kernel

theorem case10llllllllllllrrlr : EmptyBox (config 18 10) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) 19 8979) := by
  apply EmptyBox.test case10llllllllllllrrlrData
  decide +kernel

theorem case10llllllllllllrrr : EmptyBox (config 18 10) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) 4 3708) 3 9503) 20 3635) := by
  apply EmptyBox.test case10llllllllllllrrrData
  decide +kernel

theorem case10lllllllllllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 29 82533) := by
  apply EmptyBox.test case10lllllllllllrData
  decide +kernel

theorem case10llllllllllrlll : EmptyBox (config 18 10) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 28 58641) 20 5004) 2 24104) := by
  apply EmptyBox.test case10llllllllllrlllData
  decide +kernel

theorem case10llllllllllrllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 28 58641) 20 5004) 2 24104) := by
  apply EmptyBox.test case10llllllllllrllrData
  decide +kernel

theorem case10llllllllllrlr : EmptyBox (config 18 10) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 28 58641) 20 5004) := by
  apply EmptyBox.test case10llllllllllrlrData
  decide +kernel

theorem case10llllllllllrr : EmptyBox (config 18 10) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) 5 6393) 28 58641) := by
  apply EmptyBox.test case10llllllllllrrData
  decide +kernel

theorem case10lllllllllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 19 17721) := by
  apply EmptyBox.test case10lllllllllrData
  decide +kernel

theorem case10llllllllrlll : EmptyBox (config 18 10) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 29 30801) := by
  apply EmptyBox.test case10llllllllrlllData
  decide +kernel

theorem case10llllllllrllrlll : EmptyBox (config 18 10) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 29 30801) 29 73944) 5 6393) 2 23265) := by
  apply EmptyBox.test case10llllllllrllrlllData
  decide +kernel

theorem case10llllllllrllrllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 29 30801) 29 73944) 5 6393) 2 23265) := by
  apply EmptyBox.test case10llllllllrllrllrData
  decide +kernel

theorem case10llllllllrllrlr : EmptyBox (config 18 10) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 29 30801) 29 73944) 5 6393) := by
  apply EmptyBox.test case10llllllllrllrlrData
  decide +kernel

theorem case10llllllllrllrr : EmptyBox (config 18 10) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 29 30801) 29 73944) := by
  apply EmptyBox.test case10llllllllrllrrData
  decide +kernel

theorem case10llllllllrlrl : EmptyBox (config 18 10) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) := by
  apply EmptyBox.test case10llllllllrlrlData
  decide +kernel

theorem case10llllllllrlrrllll : EmptyBox (config 18 10) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 2 23265) 1 25887) := by
  apply EmptyBox.test case10llllllllrlrrllllData
  decide +kernel

theorem case10llllllllrlrrlllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 2 23265) 1 25887) := by
  apply EmptyBox.test case10llllllllrlrrlllrData
  decide +kernel

theorem case10llllllllrlrrllr : EmptyBox (config 18 10) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 2 23265) := by
  apply EmptyBox.test case10llllllllrlrrllrData
  decide +kernel

theorem case10llllllllrlrrlrl : EmptyBox (config 18 10) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 1 24840) := by
  apply EmptyBox.test case10llllllllrlrrlrlData
  decide +kernel

theorem case10llllllllrlrrlrrll : EmptyBox (config 18 10) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 1 24840) 2 23265) 29 34874) := by
  apply EmptyBox.test case10llllllllrlrrlrrllData
  decide +kernel

theorem case10llllllllrlrrlrrlrll : EmptyBox (config 18 10) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 18 10)) 20 23682) 4 19005) 5 19005) 20 13156) 4 11023) 20 9770) 5 11023) 20 7329) 4 6393) 28 89342) 20 3375) 3 9503) 29 84218) 5 6393) 1 24840) 2 23265) 29 34874) 4 9078) 3 13023) := by
  apply EmptyBox.test case10llllllllrlrrlrrlrllData
  decide +kernel
