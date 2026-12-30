module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0119

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case59llllllllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) 20 10730) 3 7927) 29 42393) 4 11023) := by
  apply EmptyBox.test case59llllllllrData
  decide +kernel

theorem case59lllllllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) 20 10730) 3 7927) 29 42393) := by
  apply EmptyBox.test case59lllllllrData
  decide +kernel

theorem case59llllllrl : EmptyBox (config 8 59) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) 20 10730) 3 7927) 5 7857) := by
  apply EmptyBox.test case59llllllrlData
  decide +kernel

theorem case59llllllrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) 20 10730) 3 7927) 5 7857) := by
  apply EmptyBox.test case59llllllrrData
  decide +kernel

theorem case59lllllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) 20 10730) := by
  apply EmptyBox.test case59lllllrData
  decide +kernel

theorem case59llllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) 5 16416) := by
  apply EmptyBox.test case59llllrData
  decide +kernel

theorem case59lllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 20 15122) := by
  apply EmptyBox.test case59lllrData
  decide +kernel

theorem case59llrllll : EmptyBox (config 8 59) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 4 24954) := by
  apply EmptyBox.test case59llrllllData
  decide +kernel

theorem case59llrlllrl : EmptyBox (config 8 59) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 4 24954) 5 10356) := by
  apply EmptyBox.test case59llrlllrlData
  decide +kernel

theorem case59llrlllrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 4 24954) 5 10356) := by
  apply EmptyBox.test case59llrlllrrData
  decide +kernel

theorem case59llrllrll : EmptyBox (config 8 59) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) := by
  apply EmptyBox.test case59llrllrllData
  decide +kernel

theorem case59llrllrlrl : EmptyBox (config 8 59) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) := by
  apply EmptyBox.test case59llrllrlrlData
  decide +kernel

theorem case59llrllrlrrl : EmptyBox (config 8 59) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) := by
  apply EmptyBox.test case59llrllrlrrlData
  decide +kernel

theorem case59llrllrlrrrll : EmptyBox (config 8 59) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) 2 10559) := by
  apply EmptyBox.test case59llrllrlrrrllData
  decide +kernel

theorem case59llrllrlrrrlrl : EmptyBox (config 8 59) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) 2 10559) 5 13591) := by
  apply EmptyBox.test case59llrllrlrrrlrlData
  decide +kernel

theorem case59llrllrlrrrlrrll : EmptyBox (config 8 59) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) 2 10559) 5 13591) 20 9360) 4 28659) := by
  apply EmptyBox.test case59llrllrlrrrlrrllData
  decide +kernel

theorem case59llrllrlrrrlrrlr : EmptyBox (config 8 59) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) 2 10559) 5 13591) 20 9360) 4 28659) := by
  apply EmptyBox.test case59llrllrlrrrlrrlrData
  decide +kernel

theorem case59llrllrlrrrlrrr : EmptyBox (config 8 59) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) 2 10559) 5 13591) 20 9360) := by
  apply EmptyBox.test case59llrllrlrrrlrrrData
  decide +kernel

theorem case59llrllrlrrrr : EmptyBox (config 8 59) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) 5 9671) 4 25684) 3 7897) 29 35235) := by
  apply EmptyBox.test case59llrllrlrrrrData
  decide +kernel

theorem case59llrllrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) 29 25965) 29 48036) := by
  apply EmptyBox.test case59llrllrrData
  decide +kernel

theorem case59llrlr : EmptyBox (config 8 59) (setLo (setHi (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 20 13860) := by
  apply EmptyBox.test case59llrlrData
  decide +kernel

theorem case59llrrl : EmptyBox (config 8 59) (setHi (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) := by
  apply EmptyBox.test case59llrrlData
  decide +kernel

theorem case59llrrrllll : EmptyBox (config 8 59) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 28 77902) 4 26712) := by
  apply EmptyBox.test case59llrrrllllData
  decide +kernel

theorem case59llrrrlllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 28 77902) 4 26712) := by
  apply EmptyBox.test case59llrrrlllrData
  decide +kernel

theorem case59llrrrllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 28 77902) := by
  apply EmptyBox.test case59llrrrllrData
  decide +kernel

theorem case59llrrrlrll : EmptyBox (config 8 59) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) := by
  apply EmptyBox.test case59llrrrlrllData
  decide +kernel

theorem case59llrrrlrlrllll : EmptyBox (config 8 59) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) 20 9711) 29 34886) 4 29445) := by
  apply EmptyBox.test case59llrrrlrlrllllData
  decide +kernel

theorem case59llrrrlrlrlllrl : EmptyBox (config 8 59) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) 20 9711) 29 34886) 4 29445) 5 21433) := by
  apply EmptyBox.test case59llrrrlrlrlllrlData
  decide +kernel

theorem case59llrrrlrlrlllrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) 20 9711) 29 34886) 4 29445) 5 21433) := by
  apply EmptyBox.test case59llrrrlrlrlllrrData
  decide +kernel

theorem case59llrrrlrlrllr : EmptyBox (config 8 59) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) 20 9711) 29 34886) := by
  apply EmptyBox.test case59llrrrlrlrllrData
  decide +kernel

theorem case59llrrrlrlrlr : EmptyBox (config 8 59) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) 20 9711) := by
  apply EmptyBox.test case59llrrrlrlrlrData
  decide +kernel

theorem case59llrrrlrlrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) 4 26379) 5 24785) := by
  apply EmptyBox.test case59llrrrlrlrrData
  decide +kernel

theorem case59llrrrlrr : EmptyBox (config 8 59) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) 29 25965) 29 47205) := by
  apply EmptyBox.test case59llrrrlrrData
  decide +kernel

theorem case59llrrrr : EmptyBox (config 8 59) (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 8 59)) 29 60408) 20 22416) 4 19005) 5 19005) 3 6532) 20 15977) := by
  apply EmptyBox.test case59llrrrrData
  decide +kernel

theorem case59lr : EmptyBox (config 8 59) (setLo (setHi (seed (config 8 59)) 29 60408) 20 22416) := by
  apply EmptyBox.test case59lrData
  decide +kernel

theorem case59r : EmptyBox (config 8 59) (setLo (seed (config 8 59)) 29 60408) := by
  apply EmptyBox.test case59rData
  decide +kernel

theorem case60lllllll : EmptyBox (config 8 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) 4 9545) := by
  apply EmptyBox.test case60lllllllData
  decide +kernel

theorem case60llllllrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) 4 9545) 5 10509) 20 6175) 4 13882) := by
  apply EmptyBox.test case60llllllrlllData
  decide +kernel

theorem case60llllllrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) 4 9545) 5 10509) 20 6175) 4 13882) := by
  apply EmptyBox.test case60llllllrllrData
  decide +kernel

theorem case60llllllrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) 4 9545) 5 10509) 20 6175) := by
  apply EmptyBox.test case60llllllrlrData
  decide +kernel

theorem case60llllllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) 4 9545) 5 10509) := by
  apply EmptyBox.test case60llllllrrData
  decide +kernel

theorem case60lllllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) 29 79426) := by
  apply EmptyBox.test case60lllllrData
  decide +kernel

theorem case60llllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 9415) := by
  apply EmptyBox.test case60llllrData
  decide +kernel

theorem case60lllrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 7985) 29 63914) 2 11975) := by
  apply EmptyBox.test case60lllrlllData
  decide +kernel

theorem case60lllrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 7985) 29 63914) 2 11975) := by
  apply EmptyBox.test case60lllrllrData
  decide +kernel

theorem case60lllrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 7985) 29 63914) := by
  apply EmptyBox.test case60lllrlrData
  decide +kernel

theorem case60lllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) 2 8783) 20 7985) := by
  apply EmptyBox.test case60lllrrData
  decide +kernel

theorem case60llr : EmptyBox (config 8 60) (setLo (setHi (setHi (seed (config 8 60)) 20 19695) 4 19005) 5 19005) := by
  apply EmptyBox.test case60llrData
  decide +kernel

theorem case60lrlllll : EmptyBox (config 8 60) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) := by
  apply EmptyBox.test case60lrlllllData
  decide +kernel

theorem case60lrllllrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) 29 32889) := by
  apply EmptyBox.test case60lrllllrlData
  decide +kernel

theorem case60lrllllrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) 29 32889) 4 24886) := by
  apply EmptyBox.test case60lrllllrrlData
  decide +kernel
