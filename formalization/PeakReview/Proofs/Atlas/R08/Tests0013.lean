module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0013

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case11rlrlrrlllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 16191) 2 24760) 4 30826) 29 28132) 5 26741) 29 54124) 2 20636) := by
  apply EmptyBox.test case11rlrlrrlllrrlrData
  decide +kernel

theorem case11rlrlrrlllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 16191) 2 24760) 4 30826) 29 28132) 5 26741) 29 54124) := by
  apply EmptyBox.test case11rlrlrrlllrrrData
  decide +kernel

theorem case11rlrlrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 16191) 2 24760) 4 30826) := by
  apply EmptyBox.test case11rlrlrrllrData
  decide +kernel

theorem case11rlrlrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 16191) 2 24760) := by
  apply EmptyBox.test case11rlrlrrlrData
  decide +kernel

theorem case11rlrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 16191) := by
  apply EmptyBox.test case11rlrlrrrData
  decide +kernel

theorem case11rlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) := by
  apply EmptyBox.test case11rlrrData
  decide +kernel

theorem case11rr : EmptyBox (config 8 11) (setLo (setLo (seed (config 8 11)) 5 19005) 20 22787) := by
  apply EmptyBox.test case11rrData
  decide +kernel

theorem case15llllllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6620) 5 4630) := by
  apply EmptyBox.test case15llllllllData
  decide +kernel

theorem case15lllllllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6620) 5 4630) := by
  apply EmptyBox.test case15lllllllrData
  decide +kernel

theorem case15llllllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6620) := by
  apply EmptyBox.test case15llllllrData
  decide +kernel

theorem case15lllllrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) 2 23265) 5 6321) := by
  apply EmptyBox.test case15lllllrlllData
  decide +kernel

theorem case15lllllrllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) 2 23265) 5 6321) 4 3402) := by
  apply EmptyBox.test case15lllllrllrlData
  decide +kernel

theorem case15lllllrllrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) 2 23265) 5 6321) 4 3402) 2 20375) := by
  apply EmptyBox.test case15lllllrllrrlData
  decide +kernel

theorem case15lllllrllrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) 2 23265) 5 6321) 4 3402) 2 20375) := by
  apply EmptyBox.test case15lllllrllrrrData
  decide +kernel

theorem case15lllllrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) 2 23265) := by
  apply EmptyBox.test case15lllllrlrData
  decide +kernel

theorem case15lllllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 20 6469) := by
  apply EmptyBox.test case15lllllrrData
  decide +kernel

theorem case15llllrlllllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) 20 7176) 28 86896) 29 26449) := by
  apply EmptyBox.test case15llllrlllllllData
  decide +kernel

theorem case15llllrllllllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) 20 7176) 28 86896) 29 26449) 3 6881) := by
  apply EmptyBox.test case15llllrllllllrlData
  decide +kernel

theorem case15llllrllllllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) 20 7176) 28 86896) 29 26449) 3 6881) := by
  apply EmptyBox.test case15llllrllllllrrData
  decide +kernel

theorem case15llllrlllllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) 20 7176) 28 86896) := by
  apply EmptyBox.test case15llllrlllllrData
  decide +kernel

theorem case15llllrllllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) 20 7176) := by
  apply EmptyBox.test case15llllrllllrData
  decide +kernel

theorem case15llllrlllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 26043) := by
  apply EmptyBox.test case15llllrlllrData
  decide +kernel

theorem case15llllrllrlllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6883) 3 2860) := by
  apply EmptyBox.test case15llllrllrlllllData
  decide +kernel

theorem case15llllrllrllllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6883) 3 2860) 2 19274) := by
  apply EmptyBox.test case15llllrllrllllrlData
  decide +kernel

theorem case15llllrllrllllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6883) 3 2860) 2 19274) := by
  apply EmptyBox.test case15llllrllrllllrrData
  decide +kernel

theorem case15llllrllrlllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6883) := by
  apply EmptyBox.test case15llllrllrlllrData
  decide +kernel

theorem case15llllrllrllrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6370) 4 13208) := by
  apply EmptyBox.test case15llllrllrllrllData
  decide +kernel

theorem case15llllrllrllrlrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6370) 4 13208) 2 19274) := by
  apply EmptyBox.test case15llllrllrllrlrlData
  decide +kernel

theorem case15llllrllrllrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6370) 4 13208) 2 19274) := by
  apply EmptyBox.test case15llllrllrllrlrrData
  decide +kernel

theorem case15llllrllrllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) 3 9431) 20 6370) := by
  apply EmptyBox.test case15llllrllrllrrData
  decide +kernel

theorem case15llllrllrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) 28 87088) := by
  apply EmptyBox.test case15llllrllrlrData
  decide +kernel

theorem case15llllrllrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 5 6393) 2 23265) := by
  apply EmptyBox.test case15llllrllrrData
  decide +kernel

theorem case15llllrlrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) := by
  apply EmptyBox.test case15llllrlrlllData
  decide +kernel

theorem case15llllrlrllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) := by
  apply EmptyBox.test case15llllrlrllrlData
  decide +kernel

theorem case15llllrlrllrrlll : EmptyBox (config 8 15) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 22592) 3 8175) := by
  apply EmptyBox.test case15llllrlrllrrlllData
  decide +kernel

theorem case15llllrlrllrrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 22592) 3 8175) := by
  apply EmptyBox.test case15llllrlrllrrllrData
  decide +kernel

theorem case15llllrlrllrrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 22592) := by
  apply EmptyBox.test case15llllrlrllrrlrData
  decide +kernel

theorem case15llllrlrllrrrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) := by
  apply EmptyBox.test case15llllrlrllrrrllData
  decide +kernel

theorem case15llllrlrllrrrlrllll : EmptyBox (config 8 15) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) := by
  apply EmptyBox.test case15llllrlrllrrrlrllllData
  decide +kernel

theorem case15llllrlrllrrrlrlllrl : EmptyBox (config 8 15) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) 20 2510) := by
  apply EmptyBox.test case15llllrlrllrrrlrlllrlData
  decide +kernel

theorem case15llllrlrllrrrlrlllrrl : EmptyBox (config 8 15) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) 20 2510) 4 17353) := by
  apply EmptyBox.test case15llllrlrllrrrlrlllrrlData
  decide +kernel

theorem case15llllrlrllrrrlrlllrrrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) 20 2510) 4 17353) 1 27763) 3 9884) := by
  apply EmptyBox.test case15llllrlrllrrrlrlllrrrllData
  decide +kernel

theorem case15llllrlrllrrrlrlllrrrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) 20 2510) 4 17353) 1 27763) 3 9884) := by
  apply EmptyBox.test case15llllrlrllrrrlrlllrrrlrData
  decide +kernel

theorem case15llllrlrllrrrlrlllrrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) 5 8836) 20 2510) 4 17353) 1 27763) := by
  apply EmptyBox.test case15llllrlrllrrrlrlllrrrrData
  decide +kernel

theorem case15llllrlrllrrrlrllr : EmptyBox (config 8 15) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) 28 68099) := by
  apply EmptyBox.test case15llllrlrllrrrlrllrData
  decide +kernel

theorem case15llllrlrllrrrlrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) 3 11682) := by
  apply EmptyBox.test case15llllrlrllrrrlrlrData
  decide +kernel

theorem case15llllrlrllrrrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) 3 8277) 20 6921) := by
  apply EmptyBox.test case15llllrlrllrrrlrrData
  decide +kernel

theorem case15llllrlrllrrrr : EmptyBox (config 8 15) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) 5 6393) 29 26449) 29 34182) 2 20791) := by
  apply EmptyBox.test case15llllrlrllrrrrData
  decide +kernel

theorem case15llllrlrlr : EmptyBox (config 8 15) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) 2 26876) := by
  apply EmptyBox.test case15llllrlrlrData
  decide +kernel

theorem case15llllrlrr : EmptyBox (config 8 15) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 4 15653) 20 9599) := by
  apply EmptyBox.test case15llllrlrrData
  decide +kernel

theorem case15llllrrll : EmptyBox (config 8 15) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 15)) 29 76604) 5 19005) 4 19005) 5 11023) 4 11023) 29 44860) 20 8767) 3 9503) := by
  apply EmptyBox.test case15llllrrllData
  decide +kernel
