module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0032

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case22llrllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 20 9453) 29 60624) 1 23262) 4 9496) := by
  apply EmptyBox.test case22llrllrlData
  decide +kernel

theorem case22llrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 20 9453) 29 60624) 1 23262) 4 9496) := by
  apply EmptyBox.test case22llrllrrData
  decide +kernel

theorem case22llrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 20 9453) 29 60624) := by
  apply EmptyBox.test case22llrlrData
  decide +kernel

theorem case22llrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (seed (config 8 22)) 4 19005) 5 19005) 3 23265) 20 9453) := by
  apply EmptyBox.test case22llrrData
  decide +kernel

theorem case22lrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) := by
  apply EmptyBox.test case22lrllllData
  decide +kernel

theorem case22lrlllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) := by
  apply EmptyBox.test case22lrlllrllData
  decide +kernel

theorem case22lrlllrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 20 10594) 2 11285) := by
  apply EmptyBox.test case22lrlllrlrllllData
  decide +kernel

theorem case22lrlllrlrlllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 20 10594) 2 11285) 4 7912) := by
  apply EmptyBox.test case22lrlllrlrlllrlData
  decide +kernel

theorem case22lrlllrlrlllrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 20 10594) 2 11285) 4 7912) 20 6293) := by
  apply EmptyBox.test case22lrlllrlrlllrrlData
  decide +kernel

theorem case22lrlllrlrlllrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 20 10594) 2 11285) 4 7912) 20 6293) := by
  apply EmptyBox.test case22lrlllrlrlllrrrData
  decide +kernel

theorem case22lrlllrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 20 10594) := by
  apply EmptyBox.test case22lrlllrlrllrData
  decide +kernel

theorem case22lrlllrlrlrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) := by
  apply EmptyBox.test case22lrlllrlrlrlData
  decide +kernel

theorem case22lrlllrlrlrrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 3 20474) := by
  apply EmptyBox.test case22lrlllrlrlrrllData
  decide +kernel

theorem case22lrlllrlrlrrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 3 20474) := by
  apply EmptyBox.test case22lrlllrlrlrrlrData
  decide +kernel

theorem case22lrlllrlrlrrrlllllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) 20 7753) 28 84940) 29 17976) := by
  apply EmptyBox.test case22lrlllrlrlrrrlllllllData
  decide +kernel

theorem case22lrlllrlrlrrrllllllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) 20 7753) 28 84940) 29 17976) 29 25096) := by
  apply EmptyBox.test case22lrlllrlrlrrrllllllrlData
  decide +kernel

theorem case22lrlllrlrlrrrllllllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) 20 7753) 28 84940) 29 17976) 29 25096) := by
  apply EmptyBox.test case22lrlllrlrlrrrllllllrrData
  decide +kernel

theorem case22lrlllrlrlrrrlllllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) 20 7753) 28 84940) := by
  apply EmptyBox.test case22lrlllrlrlrrrlllllrData
  decide +kernel

theorem case22lrlllrlrlrrrllllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) 20 7753) := by
  apply EmptyBox.test case22lrlllrlrlrrrllllrData
  decide +kernel

theorem case22lrlllrlrlrrrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) 1 25887) := by
  apply EmptyBox.test case22lrlllrlrlrrrlllrData
  decide +kernel

theorem case22lrlllrlrlrrrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 5 21659) := by
  apply EmptyBox.test case22lrlllrlrlrrrllrData
  decide +kernel

theorem case22lrlllrlrlrrrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 4 17121) 1 23265) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrllllData
  decide +kernel

theorem case22lrlllrlrlrrrlrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 4 17121) 1 23265) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlllrData
  decide +kernel

theorem case22lrlllrlrlrrrlrllrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 4 17121) 3 19874) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrllrlData
  decide +kernel

theorem case22lrlllrlrlrrrlrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 4 17121) 3 19874) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrllrrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 20 8516) 5 22572) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrllllData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrlllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 20 8516) 5 22572) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrlllrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 20 8516) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrllrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrlrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 3 20474) 20 7559) 2 14643) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrlrlllData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrlrllr : EmptyBox (config 8 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 3 20474) 20 7559) 2 14643) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrlrllrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrlrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 3 20474) 20 7559) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrlrlrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) 4 17121) 3 20474) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrlrrData
  decide +kernel

theorem case22lrlllrlrlrrrlrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) 5 21346) 1 25863) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrlrrData
  decide +kernel

theorem case22lrlllrlrlrrrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 4 15756) 28 83739) := by
  apply EmptyBox.test case22lrlllrlrlrrrlrrData
  decide +kernel

theorem case22lrlllrlrlrrrrlll : EmptyBox (config 8 22) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 28 88571) 2 14747) := by
  apply EmptyBox.test case22lrlllrlrlrrrrlllData
  decide +kernel

theorem case22lrlllrlrlrrrrllrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 28 88571) 2 14747) 20 8638) 5 25033) := by
  apply EmptyBox.test case22lrlllrlrlrrrrllrllData
  decide +kernel

theorem case22lrlllrlrlrrrrllrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 28 88571) 2 14747) 20 8638) 5 25033) := by
  apply EmptyBox.test case22lrlllrlrlrrrrllrlrData
  decide +kernel

theorem case22lrlllrlrlrrrrllrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 28 88571) 2 14747) 20 8638) := by
  apply EmptyBox.test case22lrlllrlrlrrrrllrrData
  decide +kernel

theorem case22lrlllrlrlrrrrlr : EmptyBox (config 8 22) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 28 88571) := by
  apply EmptyBox.test case22lrlllrlrlrrrrlrData
  decide +kernel

theorem case22lrlllrlrlrrrrrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 20 10762) 4 16307) := by
  apply EmptyBox.test case22lrlllrlrlrrrrrllData
  decide +kernel

theorem case22lrlllrlrlrrrrrlrl : EmptyBox (config 8 22) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 20 10762) 4 16307) 2 15079) := by
  apply EmptyBox.test case22lrlllrlrlrrrrrlrlData
  decide +kernel

theorem case22lrlllrlrlrrrrrlrr : EmptyBox (config 8 22) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 20 10762) 4 16307) 2 15079) := by
  apply EmptyBox.test case22lrlllrlrlrrrrrlrrData
  decide +kernel

theorem case22lrlllrlrlrrrrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 13403) 2 8983) 2 13276) 5 23618) 3 20474) 20 10762) := by
  apply EmptyBox.test case22lrlllrlrlrrrrrrData
  decide +kernel

theorem case22lrlllrlrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 9979) := by
  apply EmptyBox.test case22lrlllrlrrlData
  decide +kernel

theorem case22lrlllrlrrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 9979) 2 11413) := by
  apply EmptyBox.test case22lrlllrlrrrlData
  decide +kernel

theorem case22lrlllrlrrrrl : EmptyBox (config 8 22) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 9979) 2 11413) 20 7893) := by
  apply EmptyBox.test case22lrlllrlrrrrlData
  decide +kernel

theorem case22lrlllrlrrrrr : EmptyBox (config 8 22) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 4 5666) 5 26988) 4 9979) 2 11413) 20 7893) := by
  apply EmptyBox.test case22lrlllrlrrrrrData
  decide +kernel

theorem case22lrlllrrll : EmptyBox (config 8 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 29 43791) 4 11023) := by
  apply EmptyBox.test case22lrlllrrllData
  decide +kernel

theorem case22lrlllrrlrllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 29 43791) 4 11023) 5 25157) 4 15653) 20 10826) 2 11911) := by
  apply EmptyBox.test case22lrlllrrlrllllData
  decide +kernel

theorem case22lrlllrrlrlllrlllll : EmptyBox (config 8 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 22)) 4 19005) 5 19005) 29 62488) 20 15750) 3 23435) 2 5733) 29 30251) 29 43791) 4 11023) 5 25157) 4 15653) 20 10826) 2 11911) 29 35938) 5 22191) 1 25887) 28 83723) 4 13708) := by
  apply EmptyBox.test case22lrlllrrlrlllrlllllData
  decide +kernel
