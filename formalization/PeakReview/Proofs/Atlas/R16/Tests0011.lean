module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0011

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11lrlllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) := by
  apply EmptyBox.test case11lrlllrlrrData
  decide +kernel

theorem case11lrlllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) := by
  apply EmptyBox.test case11lrlllrrData
  decide +kernel

theorem case11lrllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) := by
  apply EmptyBox.test case11lrllrllData
  decide +kernel

theorem case11lrllrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) 4 26988) 5 15653) := by
  apply EmptyBox.test case11lrllrlrllData
  decide +kernel

theorem case11lrllrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) 4 26988) 5 15653) := by
  apply EmptyBox.test case11lrllrlrlrData
  decide +kernel

theorem case11lrllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) 4 26988) := by
  apply EmptyBox.test case11lrllrlrrData
  decide +kernel

theorem case11lrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) := by
  apply EmptyBox.test case11lrllrrData
  decide +kernel

theorem case11lrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) := by
  apply EmptyBox.test case11lrlrData
  decide +kernel

theorem case11lrr : EmptyBox (config 16 11) (setLo (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) := by
  apply EmptyBox.test case11lrrData
  decide +kernel

theorem case11rllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) := by
  apply EmptyBox.test case11rllllData
  decide +kernel

theorem case11rlllrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) := by
  apply EmptyBox.test case11rlllrlllData
  decide +kernel

theorem case11rlllrllrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) := by
  apply EmptyBox.test case11rlllrllrlllData
  decide +kernel

theorem case11rlllrllrllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) := by
  apply EmptyBox.test case11rlllrllrllrllData
  decide +kernel

theorem case11rlllrllrllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) 29 28728) := by
  apply EmptyBox.test case11rlllrllrllrlrlData
  decide +kernel

theorem case11rlllrllrllrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) 29 28728) 5 22000) := by
  apply EmptyBox.test case11rlllrllrllrlrrlData
  decide +kernel

theorem case11rlllrllrllrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) 29 28728) 5 22000) := by
  apply EmptyBox.test case11rlllrllrllrlrrrData
  decide +kernel

theorem case11rlllrllrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) := by
  apply EmptyBox.test case11rlllrllrllrrData
  decide +kernel

theorem case11rlllrllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) := by
  apply EmptyBox.test case11rlllrllrlrData
  decide +kernel

theorem case11rlllrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) := by
  apply EmptyBox.test case11rlllrllrrData
  decide +kernel

theorem case11rlllrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) := by
  apply EmptyBox.test case11rlllrlrllData
  decide +kernel

theorem case11rlllrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) := by
  apply EmptyBox.test case11rlllrlrlrlData
  decide +kernel

theorem case11rlllrlrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) := by
  apply EmptyBox.test case11rlllrlrlrrlData
  decide +kernel

theorem case11rlllrlrlrrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) 20 4004) := by
  apply EmptyBox.test case11rlllrlrlrrrlllData
  decide +kernel

theorem case11rlllrlrlrrrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) 20 4004) 5 23423) := by
  apply EmptyBox.test case11rlllrlrlrrrllrlData
  decide +kernel

theorem case11rlllrlrlrrrllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) 20 4004) 5 23423) := by
  apply EmptyBox.test case11rlllrlrlrrrllrrData
  decide +kernel

theorem case11rlllrlrlrrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) := by
  apply EmptyBox.test case11rlllrlrlrrrlrData
  decide +kernel

theorem case11rlllrlrlrrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) := by
  apply EmptyBox.test case11rlllrlrlrrrrData
  decide +kernel

theorem case11rlllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) := by
  apply EmptyBox.test case11rlllrlrrData
  decide +kernel

theorem case11rlllrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 29 92230) 2 24928) := by
  apply EmptyBox.test case11rlllrrllData
  decide +kernel

theorem case11rlllrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 29 92230) 2 24928) := by
  apply EmptyBox.test case11rlllrrlrData
  decide +kernel

theorem case11rlllrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 29 92230) := by
  apply EmptyBox.test case11rlllrrrData
  decide +kernel

theorem case11rllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) := by
  apply EmptyBox.test case11rllrData
  decide +kernel

theorem case11rlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) := by
  apply EmptyBox.test case11rlrllData
  decide +kernel

theorem case11rlrlrlllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) := by
  apply EmptyBox.test case11rlrlrlllllllData
  decide +kernel

theorem case11rlrlrllllllrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) 5 21846) := by
  apply EmptyBox.test case11rlrlrllllllrlllData
  decide +kernel

theorem case11rlrlrllllllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) 5 21846) := by
  apply EmptyBox.test case11rlrlrllllllrllrData
  decide +kernel

theorem case11rlrlrllllllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) 5 22774) := by
  apply EmptyBox.test case11rlrlrllllllrlrlData
  decide +kernel

theorem case11rlrlrllllllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) 5 22774) := by
  apply EmptyBox.test case11rlrlrllllllrlrrData
  decide +kernel

theorem case11rlrlrllllllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) := by
  apply EmptyBox.test case11rlrlrllllllrrData
  decide +kernel

theorem case11rlrlrlllllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 20 12546) 5 22929) := by
  apply EmptyBox.test case11rlrlrlllllrllData
  decide +kernel

theorem case11rlrlrlllllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 20 12546) 5 22929) := by
  apply EmptyBox.test case11rlrlrlllllrlrData
  decide +kernel

theorem case11rlrlrlllllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 20 12546) := by
  apply EmptyBox.test case11rlrlrlllllrrData
  decide +kernel

theorem case11rlrlrllllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) := by
  apply EmptyBox.test case11rlrlrllllrllData
  decide +kernel

theorem case11rlrlrllllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) := by
  apply EmptyBox.test case11rlrlrllllrlrlData
  decide +kernel

theorem case11rlrlrllllrlrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) 4 23635) := by
  apply EmptyBox.test case11rlrlrllllrlrrllData
  decide +kernel

theorem case11rlrlrllllrlrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) 4 23635) := by
  apply EmptyBox.test case11rlrlrllllrlrrlrData
  decide +kernel

theorem case11rlrlrllllrlrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) 4 23635) := by
  apply EmptyBox.test case11rlrlrllllrlrrrlData
  decide +kernel

theorem case11rlrlrllllrlrrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) 4 23635) := by
  apply EmptyBox.test case11rlrlrllllrlrrrrData
  decide +kernel

theorem case11rlrlrllllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) := by
  apply EmptyBox.test case11rlrlrllllrrData
  decide +kernel
