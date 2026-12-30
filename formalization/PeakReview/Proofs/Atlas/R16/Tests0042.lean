module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R16.Data0042

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case30rlllrrrrrlrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 18529) 29 27501) 3 8232) 29 36442) 3 12960) 5 27290) 4 26444) 20 9845) 5 23231) := by
  apply EmptyBox.test case30rlllrrrrrlrlrData
  decide +kernel

theorem case30rlllrrrrrlrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 18529) 29 27501) 3 8232) 29 36442) 3 12960) 5 27290) 4 26444) 20 9845) := by
  apply EmptyBox.test case30rlllrrrrrlrrData
  decide +kernel

theorem case30rlllrrrrrr : EmptyBox (config 16 30) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 18529) 29 27501) 3 8232) 29 36442) 3 12960) 5 27290) := by
  apply EmptyBox.test case30rlllrrrrrrData
  decide +kernel

theorem case30rllrll : EmptyBox (config 16 30) (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) := by
  apply EmptyBox.test case30rllrllData
  decide +kernel

theorem case30rllrlrllll : EmptyBox (config 16 30) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) := by
  apply EmptyBox.test case30rllrlrllllData
  decide +kernel

theorem case30rllrlrlllrlll : EmptyBox (config 16 30) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 20 8311) 3 9587) := by
  apply EmptyBox.test case30rllrlrlllrlllData
  decide +kernel

theorem case30rllrlrlllrllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 20 8311) 3 9587) 5 14375) := by
  apply EmptyBox.test case30rllrlrlllrllrlData
  decide +kernel

theorem case30rllrlrlllrllrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 20 8311) 3 9587) 5 14375) := by
  apply EmptyBox.test case30rllrlrlllrllrrData
  decide +kernel

theorem case30rllrlrlllrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 20 8311) := by
  apply EmptyBox.test case30rllrlrlllrlrData
  decide +kernel

theorem case30rllrlrlllrrlllll : EmptyBox (config 16 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 9935) 2 8820) := by
  apply EmptyBox.test case30rllrlrlllrrlllllData
  decide +kernel

theorem case30rllrlrlllrrllllrll : EmptyBox (config 16 30) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 9935) 2 8820) 1 25887) 3 14754) := by
  apply EmptyBox.test case30rllrlrlllrrllllrllData
  decide +kernel

theorem case30rllrlrlllrrllllrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 9935) 2 8820) 1 25887) 3 14754) := by
  apply EmptyBox.test case30rllrlrlllrrllllrlrData
  decide +kernel

theorem case30rllrlrlllrrllllrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 9935) 2 8820) 1 25887) := by
  apply EmptyBox.test case30rllrlrlllrrllllrrData
  decide +kernel

theorem case30rllrlrlllrrlllr : EmptyBox (config 16 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 9935) := by
  apply EmptyBox.test case30rllrlrlllrrlllrData
  decide +kernel

theorem case30rllrlrlllrrllrll : EmptyBox (config 16 30) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 10441) 2 8774) := by
  apply EmptyBox.test case30rllrlrlllrrllrllData
  decide +kernel

theorem case30rllrlrlllrrllrlrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 10441) 2 8774) 1 24081) := by
  apply EmptyBox.test case30rllrlrlllrrllrlrlData
  decide +kernel

theorem case30rllrlrlllrrllrlrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 10441) 2 8774) 1 24081) := by
  apply EmptyBox.test case30rllrlrlllrrllrlrrData
  decide +kernel

theorem case30rllrlrlllrrllrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) 4 21433) 19 10441) := by
  apply EmptyBox.test case30rllrlrlllrrllrrData
  decide +kernel

theorem case30rllrlrlllrrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 8047) := by
  apply EmptyBox.test case30rllrlrlllrrlrData
  decide +kernel

theorem case30rllrlrlllrrrlll : EmptyBox (config 16 30) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 9014) := by
  apply EmptyBox.test case30rllrlrlllrrrlllData
  decide +kernel

theorem case30rllrlrlllrrrllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 9014) 1 23265) := by
  apply EmptyBox.test case30rllrlrlllrrrllrlData
  decide +kernel

theorem case30rllrlrlllrrrllrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 9014) 1 23265) := by
  apply EmptyBox.test case30rllrlrlllrrrllrrData
  decide +kernel

theorem case30rllrlrlllrrrlrll : EmptyBox (config 16 30) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 20 4886) := by
  apply EmptyBox.test case30rllrlrlllrrrlrllData
  decide +kernel

theorem case30rllrlrlllrrrlrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 20 4886) := by
  apply EmptyBox.test case30rllrlrlllrrrlrlrData
  decide +kernel

theorem case30rllrlrlllrrrlrrlllll : EmptyBox (config 16 30) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) 19 12295) 20 4776) 20 2985) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrlllllData
  decide +kernel

theorem case30rllrlrlllrrrlrrllllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) 19 12295) 20 4776) 20 2985) 3 13808) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrllllrlData
  decide +kernel

theorem case30rllrlrlllrrrlrrllllrr : EmptyBox (config 16 30) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) 19 12295) 20 4776) 20 2985) 3 13808) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrllllrrData
  decide +kernel

theorem case30rllrlrlllrrrlrrlllr : EmptyBox (config 16 30) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) 19 12295) 20 4776) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrlllrData
  decide +kernel

theorem case30rllrlrlllrrrlrrllr : EmptyBox (config 16 30) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) 19 12295) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrllrData
  decide +kernel

theorem case30rllrlrlllrrrlrrlr : EmptyBox (config 16 30) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrlrData
  decide +kernel

theorem case30rllrlrlllrrrlrrrl : EmptyBox (config 16 30) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrrlData
  decide +kernel

theorem case30rllrlrlllrrrlrrrr : EmptyBox (config 16 30) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) 4 21433) 2 8963) 1 23265) 3 14754) := by
  apply EmptyBox.test case30rllrlrlllrrrlrrrrData
  decide +kernel

theorem case30rllrlrlllrrrr : EmptyBox (config 16 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 11023) 3 12502) 5 15111) 20 10664) := by
  apply EmptyBox.test case30rllrlrlllrrrrData
  decide +kernel

theorem case30rllrlrllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) := by
  apply EmptyBox.test case30rllrlrllrlData
  decide +kernel

theorem case30rllrlrllrrl : EmptyBox (config 16 30) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) := by
  apply EmptyBox.test case30rllrlrllrrlData
  decide +kernel

theorem case30rllrlrllrrrllll : EmptyBox (config 16 30) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) := by
  apply EmptyBox.test case30rllrlrllrrrllllData
  decide +kernel

theorem case30rllrlrllrrrlllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) 5 15922) := by
  apply EmptyBox.test case30rllrlrllrrrlllrlData
  decide +kernel

theorem case30rllrlrllrrrlllrrl : EmptyBox (config 16 30) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) 5 15922) 3 13168) := by
  apply EmptyBox.test case30rllrlrllrrrlllrrlData
  decide +kernel

theorem case30rllrlrllrrrlllrrrl : EmptyBox (config 16 30) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) 5 15922) 3 13168) 20 3704) := by
  apply EmptyBox.test case30rllrlrllrrrlllrrrlData
  decide +kernel

theorem case30rllrlrllrrrlllrrrr : EmptyBox (config 16 30) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) 5 15922) 3 13168) 20 3704) := by
  apply EmptyBox.test case30rllrlrllrrrlllrrrrData
  decide +kernel

theorem case30rllrlrllrrrllrl : EmptyBox (config 16 30) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) := by
  apply EmptyBox.test case30rllrlrllrrrllrlData
  decide +kernel

theorem case30rllrlrllrrrllrrl : EmptyBox (config 16 30) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (seed (config 16 30)) 4 19005) 20 21393) 29 48790) 2 7143) 5 19005) 3 7141) 28 80413) 4 24785) 2 11024) 5 6347) 3 11271) 4 21433) 20 8111) 1 23265) 5 13689) 5 16497) := by
  apply EmptyBox.test case30rllrlrllrrrllrrlData
  decide +kernel
