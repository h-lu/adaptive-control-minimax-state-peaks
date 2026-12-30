module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0038

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case16rllrllrrll : EmptyBox (config 20 16) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) 29 48790) 29 93421) 20 14869) 2 9503) 5 9783) 3 24128) 5 21367) := by
  apply EmptyBox.test case16rllrllrrllData
  decide +kernel

theorem case16rllrllrrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) 29 48790) 29 93421) 20 14869) 2 9503) 5 9783) 3 24128) 5 21367) := by
  apply EmptyBox.test case16rllrllrrlrData
  decide +kernel

theorem case16rllrllrrr : EmptyBox (config 20 16) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) 29 48790) 29 93421) 20 14869) 2 9503) 5 9783) 3 24128) := by
  apply EmptyBox.test case16rllrllrrrData
  decide +kernel

theorem case16rllrlr : EmptyBox (config 20 16) (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) 29 48790) 29 93421) 20 14869) := by
  apply EmptyBox.test case16rllrlrData
  decide +kernel

theorem case16rllrr : EmptyBox (config 20 16) (setLo (setLo (setHi (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) 29 48790) 29 93421) := by
  apply EmptyBox.test case16rllrrData
  decide +kernel

theorem case16rlr : EmptyBox (config 20 16) (setLo (setHi (setLo (seed (config 20 16)) 4 19005) 3 27827) 4 27030) := by
  apply EmptyBox.test case16rlrData
  decide +kernel

theorem case16rr : EmptyBox (config 20 16) (setLo (setLo (seed (config 20 16)) 4 19005) 3 27827) := by
  apply EmptyBox.test case16rrData
  decide +kernel

theorem case24lllllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) := by
  apply EmptyBox.test case24lllllllData
  decide +kernel

theorem case24llllllrllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) 2 4716) := by
  apply EmptyBox.test case24llllllrllllData
  decide +kernel

theorem case24llllllrlllrl : EmptyBox (config 20 24) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) 2 4716) 3 6395) := by
  apply EmptyBox.test case24llllllrlllrlData
  decide +kernel

theorem case24llllllrlllrrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) 2 4716) 3 6395) 20 4879) 4 14643) := by
  apply EmptyBox.test case24llllllrlllrrllData
  decide +kernel

theorem case24llllllrlllrrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) 2 4716) 3 6395) 20 4879) 4 14643) := by
  apply EmptyBox.test case24llllllrlllrrlrData
  decide +kernel

theorem case24llllllrlllrrr : EmptyBox (config 20 24) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) 2 4716) 3 6395) 20 4879) := by
  apply EmptyBox.test case24llllllrlllrrrData
  decide +kernel

theorem case24llllllrllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 28 77424) := by
  apply EmptyBox.test case24llllllrllrData
  decide +kernel

theorem case24llllllrlrl : EmptyBox (config 20 24) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) := by
  apply EmptyBox.test case24llllllrlrlData
  decide +kernel

theorem case24llllllrlrrlll : EmptyBox (config 20 24) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) := by
  apply EmptyBox.test case24llllllrlrrlllData
  decide +kernel

theorem case24llllllrlrrllrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) := by
  apply EmptyBox.test case24llllllrlrrllrllData
  decide +kernel

theorem case24llllllrlrrllrlrlll : EmptyBox (config 20 24) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) 5 13249) 4 13708) := by
  apply EmptyBox.test case24llllllrlrrllrlrlllData
  decide +kernel

theorem case24llllllrlrrllrlrllrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) 5 13249) 4 13708) 20 5015) 5 11706) := by
  apply EmptyBox.test case24llllllrlrrllrlrllrllData
  decide +kernel

theorem case24llllllrlrrllrlrllrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) 5 13249) 4 13708) 20 5015) 5 11706) := by
  apply EmptyBox.test case24llllllrlrrllrlrllrlrData
  decide +kernel

theorem case24llllllrlrrllrlrllrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) 5 13249) 4 13708) 20 5015) := by
  apply EmptyBox.test case24llllllrlrrllrlrllrrData
  decide +kernel

theorem case24llllllrlrrllrlrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) 5 13249) := by
  apply EmptyBox.test case24llllllrlrrllrlrlrData
  decide +kernel

theorem case24llllllrlrrllrlrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 3 12318) 19 9623) := by
  apply EmptyBox.test case24llllllrlrrllrlrrData
  decide +kernel

theorem case24llllllrlrrllrrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) := by
  apply EmptyBox.test case24llllllrlrrllrrllData
  decide +kernel

theorem case24llllllrlrrllrrlrlll : EmptyBox (config 20 24) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) 20 6043) 2 7076) := by
  apply EmptyBox.test case24llllllrlrrllrrlrlllData
  decide +kernel

theorem case24llllllrlrrllrrlrllrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) 20 6043) 2 7076) 19 8189) 5 12518) := by
  apply EmptyBox.test case24llllllrlrrllrrlrllrllData
  decide +kernel

theorem case24llllllrlrrllrrlrllrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) 20 6043) 2 7076) 19 8189) 5 12518) := by
  apply EmptyBox.test case24llllllrlrrllrrlrllrlrData
  decide +kernel

theorem case24llllllrlrrllrrlrllrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) 20 6043) 2 7076) 19 8189) := by
  apply EmptyBox.test case24llllllrlrrllrrlrllrrData
  decide +kernel

theorem case24llllllrlrrllrrlrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) 20 6043) := by
  apply EmptyBox.test case24llllllrlrrllrrlrlrData
  decide +kernel

theorem case24llllllrlrrllrrlrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) 3 13493) 5 14649) := by
  apply EmptyBox.test case24llllllrlrrllrrlrrData
  decide +kernel

theorem case24llllllrlrrllrrr : EmptyBox (config 20 24) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) 2 4983) 4 15653) 19 11196) := by
  apply EmptyBox.test case24llllllrlrrllrrrData
  decide +kernel

theorem case24llllllrlrrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) 20 8445) := by
  apply EmptyBox.test case24llllllrlrrlrData
  decide +kernel

theorem case24llllllrlrrr : EmptyBox (config 20 24) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) 5 9574) 3 9500) 28 77810) := by
  apply EmptyBox.test case24llllllrlrrrData
  decide +kernel

theorem case24llllllrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23158) := by
  apply EmptyBox.test case24llllllrrData
  decide +kernel

theorem case24lllllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) := by
  apply EmptyBox.test case24lllllrData
  decide +kernel

theorem case24llllrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) := by
  apply EmptyBox.test case24llllrllData
  decide +kernel

theorem case24llllrlrl : EmptyBox (config 20 24) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) := by
  apply EmptyBox.test case24llllrlrlData
  decide +kernel

theorem case24llllrlrrllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) := by
  apply EmptyBox.test case24llllrlrrllllData
  decide +kernel

theorem case24llllrlrrlllrllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) 28 89130) 2 11864) 10 11678) 2 10357) := by
  apply EmptyBox.test case24llllrlrrlllrllllData
  decide +kernel

theorem case24llllrlrrlllrlllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) 28 89130) 2 11864) 10 11678) 2 10357) := by
  apply EmptyBox.test case24llllrlrrlllrlllrData
  decide +kernel

theorem case24llllrlrrlllrllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) 28 89130) 2 11864) 10 11678) := by
  apply EmptyBox.test case24llllrlrrlllrllrData
  decide +kernel

theorem case24llllrlrrlllrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) 28 89130) 2 11864) := by
  apply EmptyBox.test case24llllrlrrlllrlrData
  decide +kernel

theorem case24llllrlrrlllrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) 5 3631) 28 89130) := by
  apply EmptyBox.test case24llllrlrrlllrrData
  decide +kernel

theorem case24llllrlrrllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) 4 13641) := by
  apply EmptyBox.test case24llllrlrrllrData
  decide +kernel

theorem case24llllrlrrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 20 4682) := by
  apply EmptyBox.test case24llllrlrrlrData
  decide +kernel

theorem case24llllrlrrrllllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) := by
  apply EmptyBox.test case24llllrlrrrllllllData
  decide +kernel

theorem case24llllrlrrrlllllrlll : EmptyBox (config 20 24) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 4 12475) := by
  apply EmptyBox.test case24llllrlrrrlllllrlllData
  decide +kernel

theorem case24llllrlrrrlllllrllrl : EmptyBox (config 20 24) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 4 12475) 1 25765) := by
  apply EmptyBox.test case24llllrlrrrlllllrllrlData
  decide +kernel

theorem case24llllrlrrrlllllrllrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 4 12475) 1 25765) := by
  apply EmptyBox.test case24llllrlrrrlllllrllrrData
  decide +kernel

theorem case24llllrlrrrlllllrlrlll : EmptyBox (config 20 24) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 5 11955) 20 3247) 4 12475) := by
  apply EmptyBox.test case24llllrlrrrlllllrlrlllData
  decide +kernel

theorem case24llllrlrrrlllllrlrllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 5 11955) 20 3247) 4 12475) := by
  apply EmptyBox.test case24llllrlrrrlllllrlrllrData
  decide +kernel

theorem case24llllrlrrrlllllrlrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 5 11955) 20 3247) := by
  apply EmptyBox.test case24llllrlrrrlllllrlrlrData
  decide +kernel

theorem case24llllrlrrrlllllrlrr : EmptyBox (config 20 24) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 2 10823) 5 11955) := by
  apply EmptyBox.test case24llllrlrrrlllllrlrrData
  decide +kernel

theorem case24llllrlrrrlllllrrll : EmptyBox (config 20 24) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 20 5000) 2 10823) := by
  apply EmptyBox.test case24llllrlrrrlllllrrllData
  decide +kernel

theorem case24llllrlrrrlllllrrlr : EmptyBox (config 20 24) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 20 5000) 2 10823) := by
  apply EmptyBox.test case24llllrlrrrlllllrrlrData
  decide +kernel

theorem case24llllrlrrrlllllrrr : EmptyBox (config 20 24) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) 3 12799) 5 13664) 20 5000) := by
  apply EmptyBox.test case24llllrlrrrlllllrrrData
  decide +kernel

theorem case24llllrlrrrllllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) 2 12440) := by
  apply EmptyBox.test case24llllrlrrrllllrData
  decide +kernel

theorem case24llllrlrrrlllr : EmptyBox (config 20 24) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 19 7822) := by
  apply EmptyBox.test case24llllrlrrrlllrData
  decide +kernel

theorem case24llllrlrrrllrllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 5 14788) 4 16359) 2 11864) 3 12196) := by
  apply EmptyBox.test case24llllrlrrrllrllllData
  decide +kernel

theorem case24llllrlrrrllrlllrllll : EmptyBox (config 20 24) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 5 14788) 4 16359) 2 11864) 3 12196) 19 7430) 2 10489) 5 12898) 28 31716) := by
  apply EmptyBox.test case24llllrlrrrllrlllrllllData
  decide +kernel

theorem case24llllrlrrrllrlllrlllrl : EmptyBox (config 20 24) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 20 24)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 11 19743) 4 9757) 3 8938) 5 10289) 28 93737) 20 7376) 4 14443) 5 14788) 4 16359) 2 11864) 3 12196) 19 7430) 2 10489) 5 12898) 28 31716) 3 14625) := by
  apply EmptyBox.test case24llllrlrrrllrlllrlllrlData
  decide +kernel
