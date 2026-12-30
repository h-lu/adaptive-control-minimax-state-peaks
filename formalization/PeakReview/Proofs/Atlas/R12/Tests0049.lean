module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0049

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16rllllllrllllrrllrrrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 28 31906) 11 6022) 2 10163) 5 13479) 10 12897) 5 15892) := by
  apply EmptyBox.test case16rllllllrllllrrllrrrrllData
  decide +kernel

theorem case16rllllllrllllrrllrrrrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 28 31906) 11 6022) 2 10163) 5 13479) 10 12897) 5 15892) 19 8835) 1 24895) := by
  apply EmptyBox.test case16rllllllrllllrrllrrrrlrllData
  decide +kernel

theorem case16rllllllrllllrrllrrrrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 28 31906) 11 6022) 2 10163) 5 13479) 10 12897) 5 15892) 19 8835) 1 24895) := by
  apply EmptyBox.test case16rllllllrllllrrllrrrrlrlrData
  decide +kernel

theorem case16rllllllrllllrrllrrrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 28 31906) 11 6022) 2 10163) 5 13479) 10 12897) 5 15892) 19 8835) := by
  apply EmptyBox.test case16rllllllrllllrrllrrrrlrrData
  decide +kernel

theorem case16rllllllrllllrrllrrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 28 31906) 11 6022) 2 10163) 5 13479) 10 12897) := by
  apply EmptyBox.test case16rllllllrllllrrllrrrrrData
  decide +kernel

theorem case16rllllllrllllrrlrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 5 13656) := by
  apply EmptyBox.test case16rllllllrllllrrlrlData
  decide +kernel

theorem case16rllllllrllllrrlrrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 5 13656) 29 63563) 2 13829) 5 16577) := by
  apply EmptyBox.test case16rllllllrllllrrlrrlllData
  decide +kernel

theorem case16rllllllrllllrrlrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 5 13656) 29 63563) 2 13829) 5 16577) := by
  apply EmptyBox.test case16rllllllrllllrrlrrllrData
  decide +kernel

theorem case16rllllllrllllrrlrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 5 13656) 29 63563) 2 13829) := by
  apply EmptyBox.test case16rllllllrllllrrlrrlrData
  decide +kernel

theorem case16rllllllrllllrrlrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) 2 11979) 5 13656) 29 63563) := by
  apply EmptyBox.test case16rllllllrllllrrlrrrData
  decide +kernel

theorem case16rllllllrllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) 29 46595) 5 10597) 11 20721) := by
  apply EmptyBox.test case16rllllllrllllrrrData
  decide +kernel

theorem case16rllllllrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) 3 20173) := by
  apply EmptyBox.test case16rllllllrlllrData
  decide +kernel

theorem case16rllllllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 4 22500) := by
  apply EmptyBox.test case16rllllllrllrData
  decide +kernel

theorem case16rllllllrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 10 19852) 2 11711) := by
  apply EmptyBox.test case16rllllllrlrllData
  decide +kernel

theorem case16rllllllrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 10 19852) 2 11711) := by
  apply EmptyBox.test case16rllllllrlrlrData
  decide +kernel

theorem case16rllllllrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) 20 5771) 10 19852) := by
  apply EmptyBox.test case16rllllllrlrrData
  decide +kernel

theorem case16rllllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) 2 8090) 3 21855) := by
  apply EmptyBox.test case16rllllllrrData
  decide +kernel

theorem case16rlllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) 4 26988) := by
  apply EmptyBox.test case16rlllllrData
  decide +kernel

theorem case16rllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) 28 93160) := by
  apply EmptyBox.test case16rllllrData
  decide +kernel

theorem case16rlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 20 13034) := by
  apply EmptyBox.test case16rlllrData
  decide +kernel

theorem case16rllrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) 28 93160) 4 26579) 2 5393) := by
  apply EmptyBox.test case16rllrlllllData
  decide +kernel

theorem case16rllrllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) 28 93160) 4 26579) 2 5393) 2 11768) := by
  apply EmptyBox.test case16rllrllllrlData
  decide +kernel

theorem case16rllrllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) 28 93160) 4 26579) 2 5393) 2 11768) := by
  apply EmptyBox.test case16rllrllllrrData
  decide +kernel

theorem case16rllrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) 28 93160) 4 26579) := by
  apply EmptyBox.test case16rllrlllrData
  decide +kernel

theorem case16rllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) 28 93160) := by
  apply EmptyBox.test case16rllrllrData
  decide +kernel

theorem case16rllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 3 27128) := by
  apply EmptyBox.test case16rllrlrData
  decide +kernel

theorem case16rllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) := by
  apply EmptyBox.test case16rllrrlData
  decide +kernel

theorem case16rllrrrlllllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) := by
  apply EmptyBox.test case16rllrrrlllllllllData
  decide +kernel

theorem case16rllrrrllllllllrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) := by
  apply EmptyBox.test case16rllrrrllllllllrlllllData
  decide +kernel

theorem case16rllrrrllllllllrllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrlData
  decide +kernel

theorem case16rllrrrllllllllrllllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrlData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) 29 48002) 2 9673) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrlllllData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrllllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) 29 48002) 2 9673) 20 4612) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrllllrlData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrllllrrl : EmptyBox (config 12 16) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) 29 48002) 2 9673) 20 4612) 4 19697) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrllllrrlData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrllllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) 29 48002) 2 9673) 20 4612) 4 19697) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrllllrrrData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) 29 48002) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrlllrData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) 5 20474) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrllrData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) 19 8907) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrlrData
  decide +kernel

theorem case16rllrrrllllllllrllllrrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) 20 3449) 19 4869) 28 37944) 4 20652) := by
  apply EmptyBox.test case16rllrrrllllllllrllllrrrrData
  decide +kernel

theorem case16rllrrrllllllllrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) 4 22926) := by
  apply EmptyBox.test case16rllrrrllllllllrlllrData
  decide +kernel

theorem case16rllrrrllllllllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) 28 90159) := by
  apply EmptyBox.test case16rllrrrllllllllrllrData
  decide +kernel

theorem case16rllrrrllllllllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) 5 22503) := by
  apply EmptyBox.test case16rllrrrllllllllrlrData
  decide +kernel

theorem case16rllrrrllllllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 2 8384) 3 20232) := by
  apply EmptyBox.test case16rllrrrllllllllrrData
  decide +kernel

theorem case16rllrrrlllllllrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) 2 7781) := by
  apply EmptyBox.test case16rllrrrlllllllrllllData
  decide +kernel

theorem case16rllrrrlllllllrlllrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) 2 7781) 3 18433) 20 9641) 4 20652) := by
  apply EmptyBox.test case16rllrrrlllllllrlllrlllData
  decide +kernel

theorem case16rllrrrlllllllrlllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) 2 7781) 3 18433) 20 9641) 4 20652) := by
  apply EmptyBox.test case16rllrrrlllllllrlllrllrData
  decide +kernel

theorem case16rllrrrlllllllrlllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) 2 7781) 3 18433) 20 9641) := by
  apply EmptyBox.test case16rllrrrlllllllrlllrlrData
  decide +kernel

theorem case16rllrrrlllllllrlllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) 2 7781) 3 18433) := by
  apply EmptyBox.test case16rllrrrlllllllrlllrrData
  decide +kernel

theorem case16rllrrrlllllllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) 5 22532) := by
  apply EmptyBox.test case16rllrrrlllllllrllrData
  decide +kernel

theorem case16rllrrrlllllllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) 3 21240) := by
  apply EmptyBox.test case16rllrrrlllllllrlrData
  decide +kernel

theorem case16rllrrrlllllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) 20 6115) 4 22926) := by
  apply EmptyBox.test case16rllrrrlllllllrrData
  decide +kernel

theorem case16rllrrrllllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) 5 27161) := by
  apply EmptyBox.test case16rllrrrllllllrData
  decide +kernel

theorem case16rllrrrlllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) 3 23374) := by
  apply EmptyBox.test case16rllrrrlllllrData
  decide +kernel

theorem case16rllrrrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) 29 55172) := by
  apply EmptyBox.test case16rllrrrllllrData
  decide +kernel

theorem case16rllrrrlllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 28340) := by
  apply EmptyBox.test case16rllrrrlllrData
  decide +kernel

theorem case16rllrrrllrlllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) := by
  apply EmptyBox.test case16rllrrrllrlllllData
  decide +kernel

theorem case16rllrrrllrllllrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) := by
  apply EmptyBox.test case16rllrrrllrllllrllllData
  decide +kernel

theorem case16rllrrrllrllllrlllrllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrllllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllllll : EmptyBox (config 12 16) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) 3 17368) 5 19554) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllllllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrllllllrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) 3 17368) 5 19554) 19 9493) 1 25887) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrllllllrllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrllllllrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) 3 17368) 5 19554) 19 9493) 1 25887) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrllllllrlrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrllllllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) 3 17368) 5 19554) 19 9493) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrllllllrrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) 3 17368) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllllrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrllllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 4 19959) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrllllrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrl : EmptyBox (config 12 16) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrlData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) 25 17630) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrlrlll : EmptyBox (config 12 16) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) 25 17630) 25 20875) 3 17368) 5 20965) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrlrlllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrlrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) 25 17630) 25 20875) 3 17368) 5 20965) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrlrllrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) 25 17630) 25 20875) 3 17368) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrlrlrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) 25 17630) 25 20875) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrlrrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlllrrr : EmptyBox (config 12 16) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) 5 20296) 20 5195) 4 19959) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlllrrrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrllr : EmptyBox (config 12 16) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 20 7964) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrllrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlrll : EmptyBox (config 12 16) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 4 20431) 5 20249) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlrllData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlrlr : EmptyBox (config 12 16) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 4 20431) 5 20249) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlrlrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrlrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) 2 12339) 4 20431) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrlrrData
  decide +kernel

theorem case16rllrrrllrllllrlllrlllrr : EmptyBox (config 12 16) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (seed (config 12 16)) 4 19005) 29 79595) 20 20709) 5 19005) 29 34024) 2 4807) 29 64324) 20 11837) 2 11522) 4 22367) 28 78078) 29 46750) 2 14213) 28 37944) 5 24785) 3 23346) 2 13322) 20 3841) 3 19308) 4 21276) 5 21863) 19 5393) 3 18080) := by
  apply EmptyBox.test case16rllrrrllrllllrlllrlllrrData
  decide +kernel
