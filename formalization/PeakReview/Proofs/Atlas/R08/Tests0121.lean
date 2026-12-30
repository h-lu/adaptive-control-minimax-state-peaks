module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0121

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case62lllllrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) := by
  apply EmptyBox.test case62lllllrlrData
  decide +kernel

theorem case62lllllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) := by
  apply EmptyBox.test case62lllllrrData
  decide +kernel

theorem case62llllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) := by
  apply EmptyBox.test case62llllrData
  decide +kernel

theorem case62lllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) := by
  apply EmptyBox.test case62lllrData
  decide +kernel

theorem case62llr : EmptyBox (config 8 62) (setLo (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) := by
  apply EmptyBox.test case62llrData
  decide +kernel

theorem case62lrlllll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) := by
  apply EmptyBox.test case62lrlllllData
  decide +kernel

theorem case62lrllllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) 3 9503) := by
  apply EmptyBox.test case62lrllllrlData
  decide +kernel

theorem case62lrllllrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) 3 9503) 4 24785) := by
  apply EmptyBox.test case62lrllllrrlData
  decide +kernel

theorem case62lrllllrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) 3 9503) 4 24785) := by
  apply EmptyBox.test case62lrllllrrrData
  decide +kernel

theorem case62lrlllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) := by
  apply EmptyBox.test case62lrlllrData
  decide +kernel

theorem case62lrllrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) := by
  apply EmptyBox.test case62lrllrllData
  decide +kernel

theorem case62lrllrlrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 28 88528) 4 24785) := by
  apply EmptyBox.test case62lrllrlrlllData
  decide +kernel

theorem case62lrllrlrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 28 88528) 4 24785) := by
  apply EmptyBox.test case62lrllrlrllrData
  decide +kernel

theorem case62lrllrlrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 28 88528) := by
  apply EmptyBox.test case62lrllrlrlrData
  decide +kernel

theorem case62lrllrlrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 29 64322) 4 24785) := by
  apply EmptyBox.test case62lrllrlrrllData
  decide +kernel

theorem case62lrllrlrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 29 64322) 4 24785) := by
  apply EmptyBox.test case62lrllrlrrlrData
  decide +kernel

theorem case62lrllrlrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 29 64322) := by
  apply EmptyBox.test case62lrllrlrrrData
  decide +kernel

theorem case62lrllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) := by
  apply EmptyBox.test case62lrllrrData
  decide +kernel

theorem case62lrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) := by
  apply EmptyBox.test case62lrlrlData
  decide +kernel

theorem case62lrlrrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) := by
  apply EmptyBox.test case62lrlrrlllData
  decide +kernel

theorem case62lrlrrllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) := by
  apply EmptyBox.test case62lrlrrllrlData
  decide +kernel

theorem case62lrlrrllrrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) 2 11503) 3 13988) := by
  apply EmptyBox.test case62lrlrrllrrlllData
  decide +kernel

theorem case62lrlrrllrrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) 2 11503) 3 13988) := by
  apply EmptyBox.test case62lrlrrllrrllrData
  decide +kernel

theorem case62lrlrrllrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) 2 11503) := by
  apply EmptyBox.test case62lrlrrllrrlrData
  decide +kernel

theorem case62lrlrrllrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) := by
  apply EmptyBox.test case62lrlrrllrrrData
  decide +kernel

theorem case62lrlrrlrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) := by
  apply EmptyBox.test case62lrlrrlrlllData
  decide +kernel

theorem case62lrlrrlrllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) := by
  apply EmptyBox.test case62lrlrrlrllrlData
  decide +kernel

theorem case62lrlrrlrllrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) := by
  apply EmptyBox.test case62lrlrrlrllrrlData
  decide +kernel

theorem case62lrlrrlrllrrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) 2 11503) := by
  apply EmptyBox.test case62lrlrrlrllrrrlData
  decide +kernel

theorem case62lrlrrlrllrrrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) 2 11503) 4 28925) := by
  apply EmptyBox.test case62lrlrrlrllrrrrlData
  decide +kernel

theorem case62lrlrrlrllrrrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) 2 11503) 4 28925) := by
  apply EmptyBox.test case62lrlrrlrllrrrrrData
  decide +kernel

theorem case62lrlrrlrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) := by
  apply EmptyBox.test case62lrlrrlrlrData
  decide +kernel

theorem case62lrlrrlrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) := by
  apply EmptyBox.test case62lrlrrlrrllData
  decide +kernel

theorem case62lrlrrlrrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) := by
  apply EmptyBox.test case62lrlrrlrrlrlData
  decide +kernel

theorem case62lrlrrlrrlrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) := by
  apply EmptyBox.test case62lrlrrlrrlrrlData
  decide +kernel

theorem case62lrlrrlrrlrrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) := by
  apply EmptyBox.test case62lrlrrlrrlrrrlData
  decide +kernel

theorem case62lrlrrlrrlrrrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) 3 14376) := by
  apply EmptyBox.test case62lrlrrlrrlrrrrllData
  decide +kernel

theorem case62lrlrrlrrlrrrrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) 3 14376) 29 30529) := by
  apply EmptyBox.test case62lrlrrlrrlrrrrlrlData
  decide +kernel

theorem case62lrlrrlrrlrrrrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) 3 14376) 29 30529) := by
  apply EmptyBox.test case62lrlrrlrrlrrrrlrrData
  decide +kernel

theorem case62lrlrrlrrlrrrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) := by
  apply EmptyBox.test case62lrlrrlrrlrrrrrData
  decide +kernel

theorem case62lrlrrlrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) := by
  apply EmptyBox.test case62lrlrrlrrrData
  decide +kernel

theorem case62lrlrrrllll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) := by
  apply EmptyBox.test case62lrlrrrllllData
  decide +kernel

theorem case62lrlrrrlllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) := by
  apply EmptyBox.test case62lrlrrrlllrlData
  decide +kernel

theorem case62lrlrrrlllrrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) 29 45694) 2 9453) := by
  apply EmptyBox.test case62lrlrrrlllrrlllData
  decide +kernel

theorem case62lrlrrrlllrrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) 29 45694) 2 9453) := by
  apply EmptyBox.test case62lrlrrrlllrrllrData
  decide +kernel

theorem case62lrlrrrlllrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) 29 45694) := by
  apply EmptyBox.test case62lrlrrrlllrrlrData
  decide +kernel

theorem case62lrlrrrlllrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) := by
  apply EmptyBox.test case62lrlrrrlllrrrData
  decide +kernel

theorem case62lrlrrrllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) := by
  apply EmptyBox.test case62lrlrrrllrlData
  decide +kernel

theorem case62lrlrrrllrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) 2 11503) := by
  apply EmptyBox.test case62lrlrrrllrrllData
  decide +kernel
