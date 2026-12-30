module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0017

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case20lllrrllrrlrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 4 11023) 5 5784) 29 78531) 20 8958) 5 13452) 4 15628) 29 39226) 2 5888) 5 16673) := by
  apply EmptyBox.test case20lllrrllrrlrrData
  decide +kernel

theorem case20lllrrllrrr : EmptyBox (config 8 20) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 4 11023) 5 5784) 29 78531) 20 8958) 5 13452) 4 15628) 29 39226) := by
  apply EmptyBox.test case20lllrrllrrrData
  decide +kernel

theorem case20lllrrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 4 11023) 5 5784) 29 78531) 20 8958) := by
  apply EmptyBox.test case20lllrrlrData
  decide +kernel

theorem case20lllrrr : EmptyBox (config 8 20) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 4 11023) 5 5784) 29 78531) := by
  apply EmptyBox.test case20lllrrrData
  decide +kernel

theorem case20llrllll : EmptyBox (config 8 20) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 29 60624) 20 11541) 4 7982) 5 11023) := by
  apply EmptyBox.test case20llrllllData
  decide +kernel

theorem case20llrlllr : EmptyBox (config 8 20) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 29 60624) 20 11541) 4 7982) 5 11023) := by
  apply EmptyBox.test case20llrlllrData
  decide +kernel

theorem case20llrllr : EmptyBox (config 8 20) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 29 60624) 20 11541) 4 7982) := by
  apply EmptyBox.test case20llrllrData
  decide +kernel

theorem case20llrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 29 60624) 20 11541) := by
  apply EmptyBox.test case20llrlrData
  decide +kernel

theorem case20llrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (seed (config 8 20)) 4 19005) 5 19005) 3 23265) 29 60624) := by
  apply EmptyBox.test case20llrrData
  decide +kernel

theorem case20lrlll : EmptyBox (config 8 20) (setHi (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) := by
  apply EmptyBox.test case20lrlllData
  decide +kernel

theorem case20lrllrllll : EmptyBox (config 8 20) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) := by
  apply EmptyBox.test case20lrllrllllData
  decide +kernel

theorem case20lrllrlllrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) 3 26156) 2 10345) := by
  apply EmptyBox.test case20lrllrlllrllData
  decide +kernel

theorem case20lrllrlllrlrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) 3 26156) 2 10345) 28 74443) 5 22357) := by
  apply EmptyBox.test case20lrllrlllrlrllData
  decide +kernel

theorem case20lrllrlllrlrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) 3 26156) 2 10345) 28 74443) 5 22357) := by
  apply EmptyBox.test case20lrllrlllrlrlrData
  decide +kernel

theorem case20lrllrlllrlrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) 3 26156) 2 10345) 28 74443) := by
  apply EmptyBox.test case20lrllrlllrlrrData
  decide +kernel

theorem case20lrllrlllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) 4 14964) 3 26156) := by
  apply EmptyBox.test case20lrllrlllrrData
  decide +kernel

theorem case20lrllrllr : EmptyBox (config 8 20) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 20 12114) := by
  apply EmptyBox.test case20lrllrllrData
  decide +kernel

theorem case20lrllrlrl : EmptyBox (config 8 20) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) := by
  apply EmptyBox.test case20lrllrlrlData
  decide +kernel

theorem case20lrllrlrrl : EmptyBox (config 8 20) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) := by
  apply EmptyBox.test case20lrllrlrrlData
  decide +kernel

theorem case20lrllrlrrrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) := by
  apply EmptyBox.test case20lrllrlrrrllData
  decide +kernel

theorem case20lrllrlrrrlrlll : EmptyBox (config 8 20) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) 20 12044) 3 26850) 29 21699) := by
  apply EmptyBox.test case20lrllrlrrrlrlllData
  decide +kernel

theorem case20lrllrlrrrlrllrl : EmptyBox (config 8 20) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) 20 12044) 3 26850) 29 21699) 5 27146) := by
  apply EmptyBox.test case20lrllrlrrrlrllrlData
  decide +kernel

theorem case20lrllrlrrrlrllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) 20 12044) 3 26850) 29 21699) 5 27146) := by
  apply EmptyBox.test case20lrllrlrrrlrllrrData
  decide +kernel

theorem case20lrllrlrrrlrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) 20 12044) 3 26850) := by
  apply EmptyBox.test case20lrllrlrrrlrlrData
  decide +kernel

theorem case20lrllrlrrrlrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) 4 15653) 20 12044) := by
  apply EmptyBox.test case20lrllrlrrrlrrData
  decide +kernel

theorem case20lrllrlrrrr : EmptyBox (config 8 20) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 5 24785) 29 11327) 29 17302) 5 29136) := by
  apply EmptyBox.test case20lrllrlrrrrData
  decide +kernel

theorem case20lrllrrl : EmptyBox (config 8 20) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) := by
  apply EmptyBox.test case20lrllrrlData
  decide +kernel

theorem case20lrllrrrlllll : EmptyBox (config 8 20) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 2 9851) := by
  apply EmptyBox.test case20lrllrrrlllllData
  decide +kernel

theorem case20lrllrrrllllrlll : EmptyBox (config 8 20) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 2 9851) 5 23310) 3 27502) 29 31530) := by
  apply EmptyBox.test case20lrllrrrllllrlllData
  decide +kernel

theorem case20lrllrrrllllrllr : EmptyBox (config 8 20) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 2 9851) 5 23310) 3 27502) 29 31530) := by
  apply EmptyBox.test case20lrllrrrllllrllrData
  decide +kernel

theorem case20lrllrrrllllrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 2 9851) 5 23310) 3 27502) := by
  apply EmptyBox.test case20lrllrrrllllrlrData
  decide +kernel

theorem case20lrllrrrllllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 2 9851) 5 23310) := by
  apply EmptyBox.test case20lrllrrrllllrrData
  decide +kernel

theorem case20lrllrrrlllrllll : EmptyBox (config 8 20) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 29 31530) 2 10069) := by
  apply EmptyBox.test case20lrllrrrlllrllllData
  decide +kernel

theorem case20lrllrrrlllrlllrl : EmptyBox (config 8 20) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 29 31530) 2 10069) 5 21358) := by
  apply EmptyBox.test case20lrllrrrlllrlllrlData
  decide +kernel

theorem case20lrllrrrlllrlllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 29 31530) 2 10069) 5 21358) := by
  apply EmptyBox.test case20lrllrrrlllrlllrrData
  decide +kernel

theorem case20lrllrrrlllrllrl : EmptyBox (config 8 20) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 29 31530) 5 21129) := by
  apply EmptyBox.test case20lrllrrrlllrllrlData
  decide +kernel

theorem case20lrllrrrlllrllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 29 31530) 5 21129) := by
  apply EmptyBox.test case20lrllrrrlllrllrrData
  decide +kernel

theorem case20lrllrrrlllrlrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) := by
  apply EmptyBox.test case20lrllrrrlllrlrllData
  decide +kernel

theorem case20lrllrrrlllrlrlrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 4 17066) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrllData
  decide +kernel

theorem case20lrllrrrlllrlrlrlrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 4 17066) 5 25017) 29 28064) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrlrllData
  decide +kernel

theorem case20lrllrrrlllrlrlrlrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 4 17066) 5 25017) 29 28064) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrlrlrData
  decide +kernel

theorem case20lrllrrrlllrlrlrlrrl : EmptyBox (config 8 20) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 4 17066) 5 25017) 29 28064) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrlrrlData
  decide +kernel

theorem case20lrllrrrlllrlrlrlrrr : EmptyBox (config 8 20) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 4 17066) 5 25017) 29 28064) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrlrrrData
  decide +kernel

theorem case20lrllrrrlllrlrlrrll : EmptyBox (config 8 20) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 29 34996) 4 17582) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrrllData
  decide +kernel

theorem case20lrllrrrlllrlrlrrlr : EmptyBox (config 8 20) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 29 34996) 4 17582) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrrlrData
  decide +kernel

theorem case20lrllrrrlllrlrlrrr : EmptyBox (config 8 20) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) 2 11003) 29 31530) 29 34996) := by
  apply EmptyBox.test case20lrllrrrlllrlrlrrrData
  decide +kernel

theorem case20lrllrrrlllrlrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) 5 23155) 28 64907) := by
  apply EmptyBox.test case20lrllrrrlllrlrrData
  decide +kernel

theorem case20lrllrrrlllrr : EmptyBox (config 8 20) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) 4 15616) 3 25857) := by
  apply EmptyBox.test case20lrllrrrlllrrData
  decide +kernel

theorem case20lrllrrrllr : EmptyBox (config 8 20) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 12341) := by
  apply EmptyBox.test case20lrllrrrllrData
  decide +kernel

theorem case20lrllrrrlrllll : EmptyBox (config 8 20) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 11659) 3 26903) 29 31530) 20 3943) := by
  apply EmptyBox.test case20lrllrrrlrllllData
  decide +kernel

theorem case20lrllrrrlrlllrl : EmptyBox (config 8 20) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 11659) 3 26903) 29 31530) 20 3943) 4 15653) := by
  apply EmptyBox.test case20lrllrrrlrlllrlData
  decide +kernel

theorem case20lrllrrrlrlllrrl : EmptyBox (config 8 20) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 20)) 4 19005) 5 19005) 29 59429) 20 18204) 4 11023) 29 25554) 2 6789) 29 39782) 5 26626) 20 11659) 3 26903) 29 31530) 20 3943) 4 15653) 2 13202) := by
  apply EmptyBox.test case20lrllrrrlrlllrrlData
  decide +kernel
