module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R12.Data0000

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R12

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llllllllllll : EmptyBox (config 12 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 20 4420) 4 3826) := by
  apply EmptyBox.test case00llllllllllllData
  decide +kernel

theorem case00lllllllllllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 20 4420) 4 3826) := by
  apply EmptyBox.test case00lllllllllllrData
  decide +kernel

theorem case00llllllllllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 20 4420) := by
  apply EmptyBox.test case00llllllllllrData
  decide +kernel

theorem case00lllllllllrlll : EmptyBox (config 12 0) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 5 15653) 4 4310) := by
  apply EmptyBox.test case00lllllllllrlllData
  decide +kernel

theorem case00lllllllllrllrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 5 15653) 4 4310) 5 13708) := by
  apply EmptyBox.test case00lllllllllrllrlData
  decide +kernel

theorem case00lllllllllrllrr : EmptyBox (config 12 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 5 15653) 4 4310) 5 13708) := by
  apply EmptyBox.test case00lllllllllrllrrData
  decide +kernel

theorem case00lllllllllrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 5 15653) := by
  apply EmptyBox.test case00lllllllllrlrData
  decide +kernel

theorem case00lllllllllrrlllll : EmptyBox (config 12 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) := by
  apply EmptyBox.test case00lllllllllrrlllllData
  decide +kernel

theorem case00lllllllllrrllllrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) 5 12431) := by
  apply EmptyBox.test case00lllllllllrrllllrlData
  decide +kernel

theorem case00lllllllllrrllllrrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) 5 12431) 2 20376) 3 19141) := by
  apply EmptyBox.test case00lllllllllrrllllrrllData
  decide +kernel

theorem case00lllllllllrrllllrrlrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) 5 12431) 2 20376) 3 19141) 29 41597) := by
  apply EmptyBox.test case00lllllllllrrllllrrlrlData
  decide +kernel

theorem case00lllllllllrrllllrrlrr : EmptyBox (config 12 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) 5 12431) 2 20376) 3 19141) 29 41597) := by
  apply EmptyBox.test case00lllllllllrrllllrrlrrData
  decide +kernel

theorem case00lllllllllrrllllrrr : EmptyBox (config 12 0) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) 4 4310) 5 12431) 2 20376) := by
  apply EmptyBox.test case00lllllllllrrllllrrrData
  decide +kernel

theorem case00lllllllllrrlllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) 20 4878) := by
  apply EmptyBox.test case00lllllllllrrlllrData
  decide +kernel

theorem case00lllllllllrrllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 50898) := by
  apply EmptyBox.test case00lllllllllrrllrData
  decide +kernel

theorem case00lllllllllrrlrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) := by
  apply EmptyBox.test case00lllllllllrrlrllData
  decide +kernel

theorem case00lllllllllrrlrlrlll : EmptyBox (config 12 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) 29 43077) 4 2968) := by
  apply EmptyBox.test case00lllllllllrrlrlrlllData
  decide +kernel

theorem case00lllllllllrrlrlrllrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) 29 43077) 4 2968) 28 94205) 5 16320) := by
  apply EmptyBox.test case00lllllllllrrlrlrllrllData
  decide +kernel

theorem case00lllllllllrrlrlrllrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) 29 43077) 4 2968) 28 94205) 5 16320) := by
  apply EmptyBox.test case00lllllllllrrlrlrllrlrData
  decide +kernel

theorem case00lllllllllrrlrlrllrr : EmptyBox (config 12 0) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) 29 43077) 4 2968) 28 94205) := by
  apply EmptyBox.test case00lllllllllrrlrlrllrrData
  decide +kernel

theorem case00lllllllllrrlrlrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) 29 43077) := by
  apply EmptyBox.test case00lllllllllrrlrlrlrData
  decide +kernel

theorem case00lllllllllrrlrlrr : EmptyBox (config 12 0) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) 3 19385) 2 20376) := by
  apply EmptyBox.test case00lllllllllrrlrlrrData
  decide +kernel

theorem case00lllllllllrrlrr : EmptyBox (config 12 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) 5 14375) 29 47297) := by
  apply EmptyBox.test case00lllllllllrrlrrData
  decide +kernel

theorem case00lllllllllrrr : EmptyBox (config 12 0) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) 5 11023) 29 34862) 29 58225) := by
  apply EmptyBox.test case00lllllllllrrrData
  decide +kernel

theorem case00llllllllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 20 6892) := by
  apply EmptyBox.test case00llllllllrData
  decide +kernel

theorem case00lllllllrllll : EmptyBox (config 12 0) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) := by
  apply EmptyBox.test case00lllllllrllllData
  decide +kernel

theorem case00lllllllrlllrlllll : EmptyBox (config 12 0) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 19 5849) 5 13671) := by
  apply EmptyBox.test case00lllllllrlllrlllllData
  decide +kernel

theorem case00lllllllrlllrllllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 19 5849) 5 13671) := by
  apply EmptyBox.test case00lllllllrlllrllllrData
  decide +kernel

theorem case00lllllllrlllrlllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 19 5849) := by
  apply EmptyBox.test case00lllllllrlllrlllrData
  decide +kernel

theorem case00lllllllrlllrllrlll : EmptyBox (config 12 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) := by
  apply EmptyBox.test case00lllllllrlllrllrlllData
  decide +kernel

theorem case00lllllllrlllrllrllrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) := by
  apply EmptyBox.test case00lllllllrlllrllrllrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrlll : EmptyBox (config 12 0) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 28 91022) 4 8699) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrlllData
  decide +kernel

theorem case00lllllllrlllrllrllrrrllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 28 91022) 4 8699) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrllrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 28 91022) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrlrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrlllll : EmptyBox (config 12 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 5 16781) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrlllllData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 5 16781) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllllrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrlllr : EmptyBox (config 12 0) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrlllrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrlll : EmptyBox (config 12 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) 3 23425) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrlllData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrllrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) 3 23425) 20 2440) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrllrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrllrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) 3 23425) 20 2440) 19 3925) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrllrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrllrrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) 3 23425) 20 2440) 19 3925) 2 17675) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrllrrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrllrrrr : EmptyBox (config 12 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) 3 23425) 20 2440) 19 3925) 2 17675) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrllrrrrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 2 18921) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrlrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) 20 2444) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) 20 2444) 19 3925) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrrrlData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrrrrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) 20 2444) 19 3925) 2 20066) 2 17930) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrrrrllData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrrrrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) 20 2444) 19 3925) 2 20066) 2 17930) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrrrrlrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrllrrrrrr : EmptyBox (config 12 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) 5 17597) 4 8699) 3 23425) 20 2444) 19 3925) 2 20066) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrllrrrrrrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrlr : EmptyBox (config 12 0) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) 28 89514) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrlrData
  decide +kernel

theorem case00lllllllrlllrllrllrrrrr : EmptyBox (config 12 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 3 20025) 29 20821) 29 29135) 29 32248) 2 22424) := by
  apply EmptyBox.test case00lllllllrlllrllrllrrrrrData
  decide +kernel

theorem case00lllllllrlllrllrlrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) := by
  apply EmptyBox.test case00lllllllrlllrllrlrlData
  decide +kernel

theorem case00lllllllrlllrllrlrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) 29 29135) := by
  apply EmptyBox.test case00lllllllrlllrllrlrrlData
  decide +kernel

theorem case00lllllllrlllrllrlrrrl : EmptyBox (config 12 0) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) 29 29135) 3 21896) := by
  apply EmptyBox.test case00lllllllrlllrllrlrrrlData
  decide +kernel

theorem case00lllllllrlllrllrlrrrrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) 29 29135) 3 21896) 28 84890) 5 17597) := by
  apply EmptyBox.test case00lllllllrlllrllrlrrrrllData
  decide +kernel

theorem case00lllllllrlllrllrlrrrrlrll : EmptyBox (config 12 0) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) 29 29135) 3 21896) 28 84890) 5 17597) 2 20252) 20 2609) := by
  apply EmptyBox.test case00lllllllrlllrllrlrrrrlrllData
  decide +kernel

theorem case00lllllllrlllrllrlrrrrlrlrl : EmptyBox (config 12 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 12 0)) 4 15727) 20 18326) 3 25887) 29 81591) 2 25889) 5 19005) 20 9501) 4 7431) 29 35156) 11 22449) 10 20368) 5 11023) 19 7930) 4 11201) 5 15653) 20 6869) 4 9618) 29 20821) 29 29135) 3 21896) 28 84890) 5 17597) 2 20252) 20 2609) 28 39710) := by
  apply EmptyBox.test case00lllllllrlllrllrlrrrrlrlrlData
  decide +kernel
