module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0030

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case22lllrllllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 4 5922) 20 5209) 3 20081) := by
  apply EmptyBox.test case22lllrllllrllData
  decide +kernel

theorem case22lllrllllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 4 5922) 20 5209) 3 20081) := by
  apply EmptyBox.test case22lllrllllrlrData
  decide +kernel

theorem case22lllrllllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 4 5922) 20 5209) := by
  apply EmptyBox.test case22lllrllllrrData
  decide +kernel

theorem case22lllrlllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 4 3734) := by
  apply EmptyBox.test case22lllrlllrllData
  decide +kernel

theorem case22lllrlllrlrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 4 3734) 2 13494) := by
  apply EmptyBox.test case22lllrlllrlrlData
  decide +kernel

theorem case22lllrlllrlrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 4 3734) 2 13494) 5 15399) := by
  apply EmptyBox.test case22lllrlllrlrrlData
  decide +kernel

theorem case22lllrlllrlrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 4 3734) 2 13494) 5 15399) := by
  apply EmptyBox.test case22lllrlllrlrrrData
  decide +kernel

theorem case22lllrlllrrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 29 60397) 20 7557) 2 13494) := by
  apply EmptyBox.test case22lllrlllrrlllData
  decide +kernel

theorem case22lllrlllrrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 29 60397) 20 7557) 2 13494) := by
  apply EmptyBox.test case22lllrlllrrllrData
  decide +kernel

theorem case22lllrlllrrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 29 60397) 20 7557) := by
  apply EmptyBox.test case22lllrlllrrlrData
  decide +kernel

theorem case22lllrlllrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) 5 11023) 29 33936) 29 60397) := by
  apply EmptyBox.test case22lllrlllrrrData
  decide +kernel

theorem case22lllrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 79386) := by
  apply EmptyBox.test case22lllrllrData
  decide +kernel

theorem case22lllrlrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) := by
  apply EmptyBox.test case22lllrlrlllData
  decide +kernel

theorem case22lllrlrllrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 2 12393) 4 14229) 5 10411) := by
  apply EmptyBox.test case22lllrlrllrllllData
  decide +kernel

theorem case22lllrlrllrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 2 12393) 4 14229) 5 10411) := by
  apply EmptyBox.test case22lllrlrllrlllrData
  decide +kernel

theorem case22lllrlrllrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 2 12393) 4 14229) := by
  apply EmptyBox.test case22lllrlrllrllrData
  decide +kernel

theorem case22lllrlrllrlrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 2 12393) 4 14229) := by
  apply EmptyBox.test case22lllrlrllrlrlData
  decide +kernel

theorem case22lllrlrllrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 2 12393) 4 14229) := by
  apply EmptyBox.test case22lllrlrllrlrrData
  decide +kernel

theorem case22lllrlrllrrlllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 3 20375) 19 8714) 5 16170) := by
  apply EmptyBox.test case22lllrlrllrrlllllData
  decide +kernel

theorem case22lllrlrllrrllllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 3 20375) 19 8714) 5 16170) := by
  apply EmptyBox.test case22lllrlrllrrllllrData
  decide +kernel

theorem case22lllrlrllrrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 3 20375) 19 8714) := by
  apply EmptyBox.test case22lllrlrllrrlllrData
  decide +kernel

theorem case22lllrlrllrrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 3 20375) := by
  apply EmptyBox.test case22lllrlrllrrllrData
  decide +kernel

theorem case22lllrlrllrrlrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 5 16105) 3 20367) := by
  apply EmptyBox.test case22lllrlrllrrlrllData
  decide +kernel

theorem case22lllrlrllrrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 5 16105) 3 20367) := by
  apply EmptyBox.test case22lllrlrllrrlrlrData
  decide +kernel

theorem case22lllrlrllrrlrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 5 16105) 28 58641) := by
  apply EmptyBox.test case22lllrlrllrrlrrlData
  decide +kernel

theorem case22lllrlrllrrlrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 13494) 5 16105) 28 58641) := by
  apply EmptyBox.test case22lllrlrllrrlrrrData
  decide +kernel

theorem case22lllrlrllrrrlllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 3 19931) 5 16380) 2 11189) := by
  apply EmptyBox.test case22lllrlrllrrrlllllData
  decide +kernel

theorem case22lllrlrllrrrllllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 3 19931) 5 16380) 2 11189) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrllllrlData
  decide +kernel

theorem case22lllrlrllrrrllllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 3 19931) 5 16380) 2 11189) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrllllrrData
  decide +kernel

theorem case22lllrlrllrrrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 3 19931) 5 16380) := by
  apply EmptyBox.test case22lllrlrllrrrlllrData
  decide +kernel

theorem case22lllrlrllrrrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 3 19931) := by
  apply EmptyBox.test case22lllrlrllrrrllrData
  decide +kernel

theorem case22lllrlrllrrrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 5 16645) 3 20859) 2 11048) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrlrllllData
  decide +kernel

theorem case22lllrlrllrrrlrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 5 16645) 3 20859) 2 11048) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrlrlllrData
  decide +kernel

theorem case22lllrlrllrrrlrllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 5 16645) 3 20859) 2 11048) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrlrllrlData
  decide +kernel

theorem case22lllrlrllrrrlrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 5 16645) 3 20859) 2 11048) 1 23265) := by
  apply EmptyBox.test case22lllrlrllrrrlrllrrData
  decide +kernel

theorem case22lllrlrllrrrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 2 9503) 20 10435) 4 10771) 29 77889) 29 39104) 5 6054) 5 13566) 4 14229) 2 12916) 4 16241) 5 16645) 3 20859) := by
  apply EmptyBox.test case22lllrlrllrrrlrlrData
  decide +kernel
