module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0114

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case52llllllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 80928) 3 23265) 2 9503) := by
  apply EmptyBox.test case52llllllllrData
  decide +kernel

theorem case52lllllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 80928) 3 23265) := by
  apply EmptyBox.test case52lllllllrData
  decide +kernel

theorem case52llllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 80928) := by
  apply EmptyBox.test case52llllllrData
  decide +kernel

theorem case52lllllrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 65333) 29 28034) := by
  apply EmptyBox.test case52lllllrllData
  decide +kernel

theorem case52lllllrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 65333) 29 28034) := by
  apply EmptyBox.test case52lllllrlrData
  decide +kernel

theorem case52lllllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) 5 11023) 29 65333) := by
  apply EmptyBox.test case52lllllrrData
  decide +kernel

theorem case52llllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 20 10782) := by
  apply EmptyBox.test case52llllrData
  decide +kernel

theorem case52lllrlllll : EmptyBox (config 8 52) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10881) 5 11023) := by
  apply EmptyBox.test case52lllrlllllData
  decide +kernel

theorem case52lllrllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10881) 5 11023) := by
  apply EmptyBox.test case52lllrllllrData
  decide +kernel

theorem case52lllrlllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10881) := by
  apply EmptyBox.test case52lllrlllrData
  decide +kernel

theorem case52lllrllrllll : EmptyBox (config 8 52) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 3 24241) 5 6066) := by
  apply EmptyBox.test case52lllrllrllllData
  decide +kernel

theorem case52lllrllrlllrl : EmptyBox (config 8 52) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 3 24241) 5 6066) 4 14695) := by
  apply EmptyBox.test case52lllrllrlllrlData
  decide +kernel

theorem case52lllrllrlllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 3 24241) 5 6066) 4 14695) := by
  apply EmptyBox.test case52lllrllrlllrrData
  decide +kernel

theorem case52lllrllrllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 3 24241) := by
  apply EmptyBox.test case52lllrllrllrData
  decide +kernel

theorem case52lllrllrlrl : EmptyBox (config 8 52) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 5 6796) := by
  apply EmptyBox.test case52lllrllrlrlData
  decide +kernel

theorem case52lllrllrlrrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 5 6796) 4 15168) 5 13877) := by
  apply EmptyBox.test case52lllrllrlrrllData
  decide +kernel

theorem case52lllrllrlrrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 5 6796) 4 15168) 5 13877) := by
  apply EmptyBox.test case52lllrllrlrrlrData
  decide +kernel

theorem case52lllrllrlrrr : EmptyBox (config 8 52) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) 20 4518) 5 6796) 4 15168) := by
  apply EmptyBox.test case52lllrllrlrrrData
  decide +kernel

theorem case52lllrllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) 2 9208) 20 10050) := by
  apply EmptyBox.test case52lllrllrrData
  decide +kernel

theorem case52lllrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) 29 77195) := by
  apply EmptyBox.test case52lllrlrData
  decide +kernel

theorem case52lllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 4 11023) 3 27805) := by
  apply EmptyBox.test case52lllrrData
  decide +kernel

theorem case52llrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) := by
  apply EmptyBox.test case52llrllData
  decide +kernel

theorem case52llrlrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 5 24785) := by
  apply EmptyBox.test case52llrlrllData
  decide +kernel

theorem case52llrlrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 5 24785) := by
  apply EmptyBox.test case52llrlrlrData
  decide +kernel

theorem case52llrlrrl : EmptyBox (config 8 52) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) := by
  apply EmptyBox.test case52llrlrrlData
  decide +kernel

theorem case52llrlrrrlllll : EmptyBox (config 8 52) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) 3 27116) 4 15653) := by
  apply EmptyBox.test case52llrlrrrlllllData
  decide +kernel

theorem case52llrlrrrllllrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) 3 27116) 4 15653) 5 22302) 29 28217) := by
  apply EmptyBox.test case52llrlrrrllllrllData
  decide +kernel

theorem case52llrlrrrllllrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) 3 27116) 4 15653) 5 22302) 29 28217) := by
  apply EmptyBox.test case52llrlrrrllllrlrData
  decide +kernel

theorem case52llrlrrrllllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) 3 27116) 4 15653) 5 22302) := by
  apply EmptyBox.test case52llrlrrrllllrrData
  decide +kernel

theorem case52llrlrrrlllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) 3 27116) := by
  apply EmptyBox.test case52llrlrrrlllrData
  decide +kernel

theorem case52llrlrrrllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) 20 12165) := by
  apply EmptyBox.test case52llrlrrrllrData
  decide +kernel

theorem case52llrlrrrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) 5 24785) := by
  apply EmptyBox.test case52llrlrrrlrData
  decide +kernel

theorem case52llrlrrrr : EmptyBox (config 8 52) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) 4 11023) 29 22890) 2 5777) 29 35573) := by
  apply EmptyBox.test case52llrlrrrrData
  decide +kernel

theorem case52llrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (seed (config 8 52)) 4 19005) 20 19631) 5 19005) 29 53087) := by
  apply EmptyBox.test case52llrrData
  decide +kernel

theorem case52lr : EmptyBox (config 8 52) (setLo (setHi (seed (config 8 52)) 4 19005) 20 19631) := by
  apply EmptyBox.test case52lrData
  decide +kernel

theorem case52rlllll : EmptyBox (config 8 52) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 20 12644) 2 7925) := by
  apply EmptyBox.test case52rlllllData
  decide +kernel

theorem case52rllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 20 12644) 2 7925) := by
  apply EmptyBox.test case52rllllrData
  decide +kernel

theorem case52rlllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 20 12644) := by
  apply EmptyBox.test case52rlllrData
  decide +kernel

theorem case52rllrlll : EmptyBox (config 8 52) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) := by
  apply EmptyBox.test case52rllrlllData
  decide +kernel

theorem case52rllrllrllllll : EmptyBox (config 8 52) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 22860) 4 21715) := by
  apply EmptyBox.test case52rllrllrllllllData
  decide +kernel

theorem case52rllrllrlllllrl : EmptyBox (config 8 52) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 22860) 4 21715) 2 11892) := by
  apply EmptyBox.test case52rllrllrlllllrlData
  decide +kernel

theorem case52rllrllrlllllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 22860) 4 21715) 2 11892) := by
  apply EmptyBox.test case52rllrllrlllllrrData
  decide +kernel

theorem case52rllrllrllllr : EmptyBox (config 8 52) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 22860) := by
  apply EmptyBox.test case52rllrllrllllrData
  decide +kernel

theorem case52rllrllrlllrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 23747) 2 9779) := by
  apply EmptyBox.test case52rllrllrlllrllData
  decide +kernel

theorem case52rllrllrlllrlrl : EmptyBox (config 8 52) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 23747) 2 9779) 4 21715) := by
  apply EmptyBox.test case52rllrllrlllrlrlData
  decide +kernel

theorem case52rllrllrlllrlrrl : EmptyBox (config 8 52) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 23747) 2 9779) 4 21715) 2 13509) := by
  apply EmptyBox.test case52rllrllrlllrlrrlData
  decide +kernel

theorem case52rllrllrlllrlrrr : EmptyBox (config 8 52) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 23747) 2 9779) 4 21715) 2 13509) := by
  apply EmptyBox.test case52rllrllrlllrlrrrData
  decide +kernel

theorem case52rllrllrlllrr : EmptyBox (config 8 52) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 5 23635) 3 23747) := by
  apply EmptyBox.test case52rllrllrlllrrData
  decide +kernel

theorem case52rllrllrllrl : EmptyBox (config 8 52) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 29 19326) := by
  apply EmptyBox.test case52rllrllrllrlData
  decide +kernel

theorem case52rllrllrllrrl : EmptyBox (config 8 52) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 29 19326) 2 11561) := by
  apply EmptyBox.test case52rllrllrllrrlData
  decide +kernel

theorem case52rllrllrllrrrll : EmptyBox (config 8 52) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 29 19326) 2 11561) 3 23808) 29 26451) := by
  apply EmptyBox.test case52rllrllrllrrrllData
  decide +kernel

theorem case52rllrllrllrrrlr : EmptyBox (config 8 52) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 29 19326) 2 11561) 3 23808) 29 26451) := by
  apply EmptyBox.test case52rllrllrllrrrlrData
  decide +kernel

theorem case52rllrllrllrrrr : EmptyBox (config 8 52) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 8 52)) 4 19005) 29 76158) 20 20766) 5 19005) 3 27223) 20 9019) 2 5977) 4 25458) 29 32580) 5 26988) 29 19326) 2 11561) 3 23808) := by
  apply EmptyBox.test case52rllrllrllrrrrData
  decide +kernel
