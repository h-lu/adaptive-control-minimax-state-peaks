module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R20.Data0104

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case48lrllrlrrllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) 29 35376) 2 7074) 5 24642) 29 49944) 29 41495) 4 15653) := by
  apply EmptyBox.test case48lrllrlrrllllData
  decide +kernel

theorem case48lrllrlrrlllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) 29 35376) 2 7074) 5 24642) 29 49944) 29 41495) 4 15653) := by
  apply EmptyBox.test case48lrllrlrrlllrData
  decide +kernel

theorem case48lrllrlrrllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) 29 35376) 2 7074) 5 24642) 29 49944) 29 41495) := by
  apply EmptyBox.test case48lrllrlrrllrData
  decide +kernel

theorem case48lrllrlrrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) 29 35376) 2 7074) 5 24642) 29 49944) := by
  apply EmptyBox.test case48lrllrlrrlrData
  decide +kernel

theorem case48lrllrlrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) 29 35376) 2 7074) 5 24642) := by
  apply EmptyBox.test case48lrllrlrrrData
  decide +kernel

theorem case48lrllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) 4 11023) 28 76857) := by
  apply EmptyBox.test case48lrllrrData
  decide +kernel

theorem case48lrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) 20 16807) := by
  apply EmptyBox.test case48lrlrData
  decide +kernel

theorem case48lrr : EmptyBox (config 20 48) (setLo (setLo (setHi (seed (config 20 48)) 4 19005) 5 19005) 29 70061) := by
  apply EmptyBox.test case48lrrData
  decide +kernel

theorem case48rlllllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) := by
  apply EmptyBox.test case48rlllllllData
  decide +kernel

theorem case48rllllllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) := by
  apply EmptyBox.test case48rllllllrllData
  decide +kernel

theorem case48rllllllrlrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) := by
  apply EmptyBox.test case48rllllllrlrllData
  decide +kernel

theorem case48rllllllrlrlrlll : EmptyBox (config 20 48) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) 4 21768) 20 9432) 29 28728) := by
  apply EmptyBox.test case48rllllllrlrlrlllData
  decide +kernel

theorem case48rllllllrlrlrllrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) 4 21768) 20 9432) 29 28728) 20 4258) := by
  apply EmptyBox.test case48rllllllrlrlrllrlData
  decide +kernel

theorem case48rllllllrlrlrllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) 4 21768) 20 9432) 29 28728) 20 4258) := by
  apply EmptyBox.test case48rllllllrlrlrllrrData
  decide +kernel

theorem case48rllllllrlrlrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) 4 21768) 20 9432) := by
  apply EmptyBox.test case48rllllllrlrlrlrData
  decide +kernel

theorem case48rllllllrlrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 5 12413) 4 21768) := by
  apply EmptyBox.test case48rllllllrlrlrrData
  decide +kernel

theorem case48rllllllrlrrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 19 14236) 4 21768) := by
  apply EmptyBox.test case48rllllllrlrrllData
  decide +kernel

theorem case48rllllllrlrrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 19 14236) 4 21768) := by
  apply EmptyBox.test case48rllllllrlrrlrData
  decide +kernel

theorem case48rllllllrlrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) 2 8280) 2 11684) 19 14236) := by
  apply EmptyBox.test case48rllllllrlrrrData
  decide +kernel

theorem case48rllllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) 5 9491) 3 22457) := by
  apply EmptyBox.test case48rllllllrrData
  decide +kernel

theorem case48rlllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 4 25584) := by
  apply EmptyBox.test case48rlllllrData
  decide +kernel

theorem case48rllllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) := by
  apply EmptyBox.test case48rllllrllData
  decide +kernel

theorem case48rllllrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) := by
  apply EmptyBox.test case48rllllrlrlData
  decide +kernel

theorem case48rllllrlrrllllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) 20 9062) 2 12549) 5 12504) := by
  apply EmptyBox.test case48rllllrlrrllllllData
  decide +kernel

theorem case48rllllrlrrlllllrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) 20 9062) 2 12549) 5 12504) 5 15359) := by
  apply EmptyBox.test case48rllllrlrrlllllrlData
  decide +kernel

theorem case48rllllrlrrlllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) 20 9062) 2 12549) 5 12504) 5 15359) := by
  apply EmptyBox.test case48rllllrlrrlllllrrData
  decide +kernel

theorem case48rllllrlrrllllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) 20 9062) 2 12549) := by
  apply EmptyBox.test case48rllllrlrrllllrData
  decide +kernel

theorem case48rllllrlrrlllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) 20 9062) := by
  apply EmptyBox.test case48rllllrlrrlllrData
  decide +kernel

theorem case48rllllrlrrllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) 4 24785) := by
  apply EmptyBox.test case48rllllrlrrllrData
  decide +kernel

theorem case48rllllrlrrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) 19 17451) := by
  apply EmptyBox.test case48rllllrlrrlrData
  decide +kernel

theorem case48rllllrlrrr : EmptyBox (config 20 48) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) 5 9571) 2 9503) 29 79211) := by
  apply EmptyBox.test case48rllllrlrrrData
  decide +kernel

theorem case48rllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) 29 48790) 3 22307) := by
  apply EmptyBox.test case48rllllrrData
  decide +kernel

theorem case48rlllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) 28 93393) := by
  apply EmptyBox.test case48rlllrData
  decide +kernel

theorem case48rllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 20 13950) := by
  apply EmptyBox.test case48rllrData
  decide +kernel

theorem case48rlrlllll : EmptyBox (config 20 48) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) 29 33433) := by
  apply EmptyBox.test case48rlrlllllData
  decide +kernel

theorem case48rlrllllrll : EmptyBox (config 20 48) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) 29 33433) 29 49922) 2 4868) := by
  apply EmptyBox.test case48rlrllllrllData
  decide +kernel

theorem case48rlrllllrlrl : EmptyBox (config 20 48) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) 29 33433) 29 49922) 2 4868) 4 23568) := by
  apply EmptyBox.test case48rlrllllrlrlData
  decide +kernel

theorem case48rlrllllrlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) 29 33433) 29 49922) 2 4868) 4 23568) := by
  apply EmptyBox.test case48rlrllllrlrrData
  decide +kernel

theorem case48rlrllllrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) 29 33433) 29 49922) := by
  apply EmptyBox.test case48rlrllllrrData
  decide +kernel

theorem case48rlrlllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) 28 76856) := by
  apply EmptyBox.test case48rlrlllrData
  decide +kernel

theorem case48rlrllr : EmptyBox (config 20 48) (setLo (setHi (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) 4 26988) := by
  apply EmptyBox.test case48rlrllrData
  decide +kernel

theorem case48rlrlr : EmptyBox (config 20 48) (setLo (setHi (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) 5 24643) := by
  apply EmptyBox.test case48rlrlrData
  decide +kernel

theorem case48rlrr : EmptyBox (config 20 48) (setLo (setLo (setHi (setLo (seed (config 20 48)) 4 19005) 20 19893) 5 19005) 29 72693) := by
  apply EmptyBox.test case48rlrrData
  decide +kernel

theorem case48rr : EmptyBox (config 20 48) (setLo (setLo (seed (config 20 48)) 4 19005) 20 19893) := by
  apply EmptyBox.test case48rrData
  decide +kernel

theorem case56llllllllll : EmptyBox (config 20 56) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 28 77810) 11 21547) 5 7696) := by
  apply EmptyBox.test case56llllllllllData
  decide +kernel

theorem case56lllllllllr : EmptyBox (config 20 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 28 77810) 11 21547) 5 7696) := by
  apply EmptyBox.test case56lllllllllrData
  decide +kernel

theorem case56llllllllr : EmptyBox (config 20 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 28 77810) 11 21547) := by
  apply EmptyBox.test case56llllllllrData
  decide +kernel

theorem case56lllllllr : EmptyBox (config 20 56) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 28 77810) := by
  apply EmptyBox.test case56lllllllrData
  decide +kernel

theorem case56llllllrllll : EmptyBox (config 20 56) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) := by
  apply EmptyBox.test case56llllllrllllData
  decide +kernel

theorem case56llllllrlllrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) := by
  apply EmptyBox.test case56llllllrlllrlData
  decide +kernel

theorem case56llllllrlllrrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) := by
  apply EmptyBox.test case56llllllrlllrrllData
  decide +kernel

theorem case56llllllrlllrrlrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) := by
  apply EmptyBox.test case56llllllrlllrrlrlData
  decide +kernel

theorem case56llllllrlllrrlrrllll : EmptyBox (config 20 56) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) := by
  apply EmptyBox.test case56llllllrlllrrlrrllllData
  decide +kernel

theorem case56llllllrlllrrlrrlllrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) 5 7731) := by
  apply EmptyBox.test case56llllllrlllrrlrrlllrlData
  decide +kernel

theorem case56llllllrlllrrlrrlllrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) 5 7731) 3 12844) := by
  apply EmptyBox.test case56llllllrlllrrlrrlllrrlData
  decide +kernel

theorem case56llllllrlllrrlrrlllrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) 5 7731) 3 12844) 19 2314) := by
  apply EmptyBox.test case56llllllrlllrrlrrlllrrrlData
  decide +kernel

theorem case56llllllrlllrrlrrlllrrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) 5 7731) 3 12844) 19 2314) 4 11849) := by
  apply EmptyBox.test case56llllllrlllrrlrrlllrrrrlData
  decide +kernel

theorem case56llllllrlllrrlrrlllrrrrr : EmptyBox (config 20 56) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) 2 6853) 5 7731) 3 12844) 19 2314) 4 11849) := by
  apply EmptyBox.test case56llllllrlllrrlrrlllrrrrrData
  decide +kernel

theorem case56llllllrlllrrlrrllr : EmptyBox (config 20 56) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5190) := by
  apply EmptyBox.test case56llllllrlllrrlrrllrData
  decide +kernel

theorem case56llllllrlllrrlrrlrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5383) 2 6756) := by
  apply EmptyBox.test case56llllllrlllrrlrrlrllData
  decide +kernel

theorem case56llllllrlllrrlrrlrlrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5383) 2 6756) 11 14989) := by
  apply EmptyBox.test case56llllllrlllrrlrrlrlrlData
  decide +kernel

theorem case56llllllrlllrrlrrlrlrr : EmptyBox (config 20 56) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5383) 2 6756) 11 14989) := by
  apply EmptyBox.test case56llllllrlllrrlrrlrlrrData
  decide +kernel

theorem case56llllllrlllrrlrrlrr : EmptyBox (config 20 56) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) 4 12766) 19 5383) := by
  apply EmptyBox.test case56llllllrlllrrlrrlrrData
  decide +kernel

theorem case56llllllrlllrrlrrr : EmptyBox (config 20 56) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 5553) 3 9736) 20 3878) := by
  apply EmptyBox.test case56llllllrlllrrlrrrData
  decide +kernel

theorem case56llllllrlllrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) := by
  apply EmptyBox.test case56llllllrlllrrrlData
  decide +kernel

theorem case56llllllrlllrrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) 3 12100) := by
  apply EmptyBox.test case56llllllrlllrrrrlData
  decide +kernel

theorem case56llllllrlllrrrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) 3 12100) 5 6162) := by
  apply EmptyBox.test case56llllllrlllrrrrrlData
  decide +kernel

theorem case56llllllrlllrrrrrrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) 3 12100) 5 6162) 20 3803) 4 16390) := by
  apply EmptyBox.test case56llllllrlllrrrrrrllData
  decide +kernel

theorem case56llllllrlllrrrrrrlr : EmptyBox (config 20 56) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) 3 12100) 5 6162) 20 3803) 4 16390) := by
  apply EmptyBox.test case56llllllrlllrrrrrrlrData
  decide +kernel

theorem case56llllllrlllrrrrrrr : EmptyBox (config 20 56) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) 2 4454) 3 6184) 4 14497) 5 3497) 3 12100) 5 6162) 20 3803) := by
  apply EmptyBox.test case56llllllrlllrrrrrrrData
  decide +kernel

theorem case56llllllrllr : EmptyBox (config 20 56) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 28 77395) := by
  apply EmptyBox.test case56llllllrllrData
  decide +kernel

theorem case56llllllrlrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) := by
  apply EmptyBox.test case56llllllrlrlData
  decide +kernel

theorem case56llllllrlrrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) := by
  apply EmptyBox.test case56llllllrlrrllData
  decide +kernel

theorem case56llllllrlrrlrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) := by
  apply EmptyBox.test case56llllllrlrrlrllData
  decide +kernel

theorem case56llllllrlrrlrlrlllll : EmptyBox (config 20 56) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) := by
  apply EmptyBox.test case56llllllrlrrlrlrlllllData
  decide +kernel

theorem case56llllllrlrrlrlrllllrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrlData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrlData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrrll : EmptyBox (config 20 56) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) 5 11118) 2 6252) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrrllData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrrlrl : EmptyBox (config 20 56) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) 5 11118) 2 6252) 4 12580) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrrlrlData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrrlrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) 5 11118) 2 6252) 4 12580) 19 3404) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrrlrrlData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrrlrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) 5 11118) 2 6252) 4 12580) 19 3404) 28 27159) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrrlrrrlData
  decide +kernel

theorem case56llllllrlrrlrlrllllrrrlrrrrl : EmptyBox (config 20 56) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 20 56)) 20 22572) 4 19005) 29 48790) 5 18324) 2 8591) 10 21145) 4 11023) 11 23153) 5 9574) 3 9500) 28 77810) 2 4983) 4 15653) 3 12312) 5 13249) 20 5136) 4 13708) 19 6946) 3 13904) 1 6881) 20 2285) 5 11118) 2 6252) 4 12580) 19 3404) 28 27159) 3 15342) := by
  apply EmptyBox.test case56llllllrlrrlrlrllllrrrlrrrrlData
  decide +kernel
