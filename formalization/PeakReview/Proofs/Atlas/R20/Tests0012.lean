module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0012

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case09llrllllllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) 29 33140) 29 51767) 29 68476) 4 8532) := by
  apply EmptyBox.test case09llrllllllrlrrlrData
  decide +kernel

theorem case09llrllllllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) 29 33140) 29 51767) 29 68476) := by
  apply EmptyBox.test case09llrllllllrlrrrData
  decide +kernel

theorem case09llrllllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) := by
  apply EmptyBox.test case09llrllllllrrData
  decide +kernel

theorem case09llrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) := by
  apply EmptyBox.test case09llrlllllrData
  decide +kernel

theorem case09llrllllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) := by
  apply EmptyBox.test case09llrllllrlllData
  decide +kernel

theorem case09llrllllrllrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) := by
  apply EmptyBox.test case09llrllllrllrllllllData
  decide +kernel

theorem case09llrllllrllrlllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) 29 59416) 4 8175) := by
  apply EmptyBox.test case09llrllllrllrlllllrllData
  decide +kernel

theorem case09llrllllrllrlllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) 29 59416) 4 8175) := by
  apply EmptyBox.test case09llrllllrllrlllllrlrData
  decide +kernel

theorem case09llrllllrllrlllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) 29 59416) := by
  apply EmptyBox.test case09llrllllrllrlllllrrData
  decide +kernel

theorem case09llrllllrllrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) := by
  apply EmptyBox.test case09llrllllrllrllllrData
  decide +kernel

theorem case09llrllllrllrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) := by
  apply EmptyBox.test case09llrllllrllrlllrlData
  decide +kernel

theorem case09llrllllrllrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) := by
  apply EmptyBox.test case09llrllllrllrlllrrlData
  decide +kernel

theorem case09llrllllrllrlllrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) := by
  apply EmptyBox.test case09llrllllrllrlllrrrlllData
  decide +kernel

theorem case09llrllllrllrlllrrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) := by
  apply EmptyBox.test case09llrllllrllrlllrrrllrlData
  decide +kernel

theorem case09llrllllrllrlllrrrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) 20 1565) := by
  apply EmptyBox.test case09llrllllrllrlllrrrllrrlData
  decide +kernel

theorem case09llrllllrllrlllrrrllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) 20 1565) 4 9448) := by
  apply EmptyBox.test case09llrllllrllrlllrrrllrrrlData
  decide +kernel

theorem case09llrllllrllrlllrrrllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) 20 1565) 4 9448) := by
  apply EmptyBox.test case09llrllllrllrlllrrrllrrrrData
  decide +kernel

theorem case09llrllllrllrlllrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) := by
  apply EmptyBox.test case09llrllllrllrlllrrrlrData
  decide +kernel

theorem case09llrllllrllrlllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) := by
  apply EmptyBox.test case09llrllllrllrlllrrrrData
  decide +kernel

theorem case09llrllllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) := by
  apply EmptyBox.test case09llrllllrllrllrData
  decide +kernel

theorem case09llrllllrllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) := by
  apply EmptyBox.test case09llrllllrllrlrlllData
  decide +kernel

theorem case09llrllllrllrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) := by
  apply EmptyBox.test case09llrllllrllrlrllrlData
  decide +kernel

theorem case09llrllllrllrlrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) := by
  apply EmptyBox.test case09llrllllrllrlrllrrlData
  decide +kernel

theorem case09llrllllrllrlrllrrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) 28 56147) 2 21896) := by
  apply EmptyBox.test case09llrllllrllrlrllrrrllllData
  decide +kernel

theorem case09llrllllrllrlrllrrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) 28 56147) 2 21896) := by
  apply EmptyBox.test case09llrllllrllrlrllrrrlllrData
  decide +kernel

theorem case09llrllllrllrlrllrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) 28 56147) := by
  apply EmptyBox.test case09llrllllrllrlrllrrrllrData
  decide +kernel

theorem case09llrllllrllrlrllrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) := by
  apply EmptyBox.test case09llrllllrllrlrllrrrlrData
  decide +kernel

theorem case09llrllllrllrlrllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) := by
  apply EmptyBox.test case09llrllllrllrlrllrrrrData
  decide +kernel

theorem case09llrllllrllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) := by
  apply EmptyBox.test case09llrllllrllrlrlrData
  decide +kernel

theorem case09llrllllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) := by
  apply EmptyBox.test case09llrllllrllrlrrData
  decide +kernel

theorem case09llrllllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) := by
  apply EmptyBox.test case09llrllllrllrrData
  decide +kernel

theorem case09llrllllrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) := by
  apply EmptyBox.test case09llrllllrlrllllData
  decide +kernel

theorem case09llrllllrlrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) := by
  apply EmptyBox.test case09llrllllrlrlllrlllData
  decide +kernel

theorem case09llrllllrlrlllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) := by
  apply EmptyBox.test case09llrllllrlrlllrllrlData
  decide +kernel

theorem case09llrllllrlrlllrllrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) 20 2873) 3 14517) := by
  apply EmptyBox.test case09llrllllrlrlllrllrrlllData
  decide +kernel

theorem case09llrllllrlrlllrllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) 20 2873) 3 14517) := by
  apply EmptyBox.test case09llrllllrlrlllrllrrllrData
  decide +kernel

theorem case09llrllllrlrlllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) 20 2873) := by
  apply EmptyBox.test case09llrllllrlrlllrllrrlrData
  decide +kernel

theorem case09llrllllrlrlllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) := by
  apply EmptyBox.test case09llrllllrlrlllrllrrrData
  decide +kernel

theorem case09llrllllrlrlllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) := by
  apply EmptyBox.test case09llrllllrlrlllrlrData
  decide +kernel

theorem case09llrllllrlrlllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) := by
  apply EmptyBox.test case09llrllllrlrlllrrllData
  decide +kernel

theorem case09llrllllrlrlllrrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) 19 5682) 4 9499) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrlllllData
  decide +kernel

theorem case09llrllllrlrlllrrlrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) 19 5682) 4 9499) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrllllrData
  decide +kernel

theorem case09llrllllrlrlllrrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) 19 5682) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrlllrData
  decide +kernel

theorem case09llrllllrlrlllrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrllrData
  decide +kernel

theorem case09llrllllrlrlllrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrlrData
  decide +kernel

theorem case09llrllllrlrlllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) := by
  apply EmptyBox.test case09llrllllrlrlllrrlrrData
  decide +kernel

theorem case09llrllllrlrlllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) := by
  apply EmptyBox.test case09llrllllrlrlllrrrlData
  decide +kernel

theorem case09llrllllrlrlllrrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) := by
  apply EmptyBox.test case09llrllllrlrlllrrrrllData
  decide +kernel

theorem case09llrllllrlrlllrrrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) 19 5926) 4 9499) := by
  apply EmptyBox.test case09llrllllrlrlllrrrrlrllData
  decide +kernel

theorem case09llrllllrlrlllrrrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) 19 5926) 4 9499) := by
  apply EmptyBox.test case09llrllllrlrlllrrrrlrlrData
  decide +kernel

theorem case09llrllllrlrlllrrrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) 19 5926) := by
  apply EmptyBox.test case09llrllllrlrlllrrrrlrrData
  decide +kernel

theorem case09llrllllrlrlllrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) := by
  apply EmptyBox.test case09llrllllrlrlllrrrrrData
  decide +kernel

theorem case09llrllllrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) := by
  apply EmptyBox.test case09llrllllrlrllrData
  decide +kernel

theorem case09llrllllrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) := by
  apply EmptyBox.test case09llrllllrlrlrlData
  decide +kernel

theorem case09llrllllrlrlrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) := by
  apply EmptyBox.test case09llrllllrlrlrrllllData
  decide +kernel

theorem case09llrllllrlrlrrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) := by
  apply EmptyBox.test case09llrllllrlrlrrlllrlData
  decide +kernel

theorem case09llrllllrlrlrrlllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) 29 67165) 5 9510) := by
  apply EmptyBox.test case09llrllllrlrlrrlllrrllData
  decide +kernel

theorem case09llrllllrlrlrrlllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) 29 67165) 5 9510) := by
  apply EmptyBox.test case09llrllllrlrlrrlllrrlrData
  decide +kernel

theorem case09llrllllrlrlrrlllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) 29 67165) := by
  apply EmptyBox.test case09llrllllrlrlrrlllrrrData
  decide +kernel

theorem case09llrllllrlrlrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) := by
  apply EmptyBox.test case09llrllllrlrlrrllrData
  decide +kernel

theorem case09llrllllrlrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) := by
  apply EmptyBox.test case09llrllllrlrlrrlrData
  decide +kernel

theorem case09llrllllrlrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) := by
  apply EmptyBox.test case09llrllllrlrlrrrlData
  decide +kernel
