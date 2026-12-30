module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0006

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case04lrrllrlllrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) 2 20369) 5 28454) 4 21779) := by
  apply EmptyBox.test case04lrrllrlllrllrrData
  decide +kernel

theorem case04lrrllrlllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) 2 20369) := by
  apply EmptyBox.test case04lrrllrlllrlrData
  decide +kernel

theorem case04lrrllrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) := by
  apply EmptyBox.test case04lrrllrlllrrData
  decide +kernel

theorem case04lrrllrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) := by
  apply EmptyBox.test case04lrrllrllrData
  decide +kernel

theorem case04lrrllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) := by
  apply EmptyBox.test case04lrrllrlrData
  decide +kernel

theorem case04lrrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) := by
  apply EmptyBox.test case04lrrllrrData
  decide +kernel

theorem case04lrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) := by
  apply EmptyBox.test case04lrrlrData
  decide +kernel

theorem case04lrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) := by
  apply EmptyBox.test case04lrrrData
  decide +kernel

theorem case04r : EmptyBox (config 8 4) (setLo (seed (config 8 4)) 29 68388) := by
  apply EmptyBox.test case04rData
  decide +kernel

theorem case06llllllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) := by
  apply EmptyBox.test case06llllllllData
  decide +kernel

theorem case06lllllllrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) 5 11023) := by
  apply EmptyBox.test case06lllllllrlllData
  decide +kernel

theorem case06lllllllrllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) 5 11023) 4 9876) := by
  apply EmptyBox.test case06lllllllrllrlData
  decide +kernel

theorem case06lllllllrllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) 5 11023) 4 9876) := by
  apply EmptyBox.test case06lllllllrllrrData
  decide +kernel

theorem case06lllllllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) := by
  apply EmptyBox.test case06lllllllrlrData
  decide +kernel

theorem case06lllllllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) := by
  apply EmptyBox.test case06lllllllrrData
  decide +kernel

theorem case06llllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) := by
  apply EmptyBox.test case06llllllrData
  decide +kernel

theorem case06lllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) := by
  apply EmptyBox.test case06lllllrData
  decide +kernel

theorem case06llllrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) := by
  apply EmptyBox.test case06llllrllData
  decide +kernel

theorem case06llllrlrllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 5 23635) := by
  apply EmptyBox.test case06llllrlrllllData
  decide +kernel

theorem case06llllrlrlllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 5 23635) := by
  apply EmptyBox.test case06llllrlrlllrData
  decide +kernel

theorem case06llllrlrllrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 3 25311) := by
  apply EmptyBox.test case06llllrlrllrlllData
  decide +kernel

theorem case06llllrlrllrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 3 25311) := by
  apply EmptyBox.test case06llllrlrllrllrData
  decide +kernel

theorem case06llllrlrllrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 29 18612) := by
  apply EmptyBox.test case06llllrlrllrlrlData
  decide +kernel

theorem case06llllrlrllrlrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 29 18612) 29 23961) := by
  apply EmptyBox.test case06llllrlrllrlrrlData
  decide +kernel

theorem case06llllrlrllrlrrr : EmptyBox (config 8 6) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 29 18612) 29 23961) := by
  apply EmptyBox.test case06llllrlrllrlrrrData
  decide +kernel

theorem case06llllrlrllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) := by
  apply EmptyBox.test case06llllrlrllrrData
  decide +kernel

theorem case06llllrlrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) := by
  apply EmptyBox.test case06llllrlrlrlData
  decide +kernel

theorem case06llllrlrlrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) := by
  apply EmptyBox.test case06llllrlrlrrlData
  decide +kernel

theorem case06llllrlrlrrrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) := by
  apply EmptyBox.test case06llllrlrlrrrllData
  decide +kernel

theorem case06llllrlrlrrrlrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) 28 89749) 4 11618) := by
  apply EmptyBox.test case06llllrlrlrrrlrllData
  decide +kernel

theorem case06llllrlrlrrrlrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) 28 89749) 4 11618) := by
  apply EmptyBox.test case06llllrlrlrrrlrlrData
  decide +kernel

theorem case06llllrlrlrrrlrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) 28 89749) := by
  apply EmptyBox.test case06llllrlrlrrrlrrData
  decide +kernel

theorem case06llllrlrlrrrr : EmptyBox (config 8 6) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) := by
  apply EmptyBox.test case06llllrlrlrrrrData
  decide +kernel

theorem case06llllrlrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) := by
  apply EmptyBox.test case06llllrlrrData
  decide +kernel

theorem case06llllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) := by
  apply EmptyBox.test case06llllrrData
  decide +kernel

theorem case06lllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) := by
  apply EmptyBox.test case06lllrData
  decide +kernel

theorem case06llrllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) := by
  apply EmptyBox.test case06llrllllData
  decide +kernel

theorem case06llrlllrlllllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) 5 23254) 20 4080) := by
  apply EmptyBox.test case06llrlllrlllllllData
  decide +kernel

theorem case06llrlllrllllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) 5 23254) 20 4080) := by
  apply EmptyBox.test case06llrlllrllllllrData
  decide +kernel

theorem case06llrlllrlllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) 5 23254) := by
  apply EmptyBox.test case06llrlllrlllllrData
  decide +kernel

theorem case06llrlllrllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) := by
  apply EmptyBox.test case06llrlllrllllrData
  decide +kernel

theorem case06llrlllrlllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) := by
  apply EmptyBox.test case06llrlllrlllrData
  decide +kernel

theorem case06llrlllrllrlllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) 4 19875) 29 23687) := by
  apply EmptyBox.test case06llrlllrllrlllllData
  decide +kernel

theorem case06llrlllrllrllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) 4 19875) 29 23687) := by
  apply EmptyBox.test case06llrlllrllrllllrData
  decide +kernel

theorem case06llrlllrllrlllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) 4 19875) := by
  apply EmptyBox.test case06llrlllrllrlllrData
  decide +kernel

theorem case06llrlllrllrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) := by
  apply EmptyBox.test case06llrlllrllrllrData
  decide +kernel

theorem case06llrlllrllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) := by
  apply EmptyBox.test case06llrlllrllrlrData
  decide +kernel

theorem case06llrlllrllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) := by
  apply EmptyBox.test case06llrlllrllrrData
  decide +kernel
