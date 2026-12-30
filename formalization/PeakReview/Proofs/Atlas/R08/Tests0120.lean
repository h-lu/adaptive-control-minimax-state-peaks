module

public import PeakReview.Proofs.DualLookup
public import PeakReview.Proofs.Atlas.R08.Data0120

/-! Independent checks of the integer combinations on closed subboxes. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case60lrllllrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) 29 32889) 4 24886) := by
  apply EmptyBox.test case60lrllllrrrData
  decide +kernel

theorem case60lrlllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) := by
  apply EmptyBox.test case60lrlllrData
  decide +kernel

theorem case60lrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) := by
  apply EmptyBox.test case60lrllrData
  decide +kernel

theorem case60lrlrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) := by
  apply EmptyBox.test case60lrlrllData
  decide +kernel

theorem case60lrlrlrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) := by
  apply EmptyBox.test case60lrlrlrllData
  decide +kernel

theorem case60lrlrlrlrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) := by
  apply EmptyBox.test case60lrlrlrlrllData
  decide +kernel

theorem case60lrlrlrlrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) 3 11145) := by
  apply EmptyBox.test case60lrlrlrlrlrlData
  decide +kernel

theorem case60lrlrlrlrlrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) 3 11145) 4 28138) := by
  apply EmptyBox.test case60lrlrlrlrlrrlData
  decide +kernel

theorem case60lrlrlrlrlrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) 3 11145) 4 28138) := by
  apply EmptyBox.test case60lrlrlrlrlrrrData
  decide +kernel

theorem case60lrlrlrlrrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) := by
  apply EmptyBox.test case60lrlrlrlrrlllData
  decide +kernel

theorem case60lrlrlrlrrllrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) := by
  apply EmptyBox.test case60lrlrlrlrrllrlData
  decide +kernel

theorem case60lrlrlrlrrllrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) 29 25821) := by
  apply EmptyBox.test case60lrlrlrlrrllrrlData
  decide +kernel

theorem case60lrlrlrlrrllrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) 29 25821) 5 27614) := by
  apply EmptyBox.test case60lrlrlrlrrllrrrlData
  decide +kernel

theorem case60lrlrlrlrrllrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) 29 25821) 5 27614) := by
  apply EmptyBox.test case60lrlrlrlrrllrrrrData
  decide +kernel

theorem case60lrlrlrlrrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) := by
  apply EmptyBox.test case60lrlrlrlrrlrData
  decide +kernel

theorem case60lrlrlrlrrrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) := by
  apply EmptyBox.test case60lrlrlrlrrrlllData
  decide +kernel

theorem case60lrlrlrlrrrllrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) := by
  apply EmptyBox.test case60lrlrlrlrrrllrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) 4 24249) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrrrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrrrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) 4 24249) 5 29779) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrrrrrlData
  decide +kernel

theorem case60lrlrlrlrrrllrrrrrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) 4 24249) 5 29779) := by
  apply EmptyBox.test case60lrlrlrlrrrllrrrrrrrrData
  decide +kernel

theorem case60lrlrlrlrrrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) := by
  apply EmptyBox.test case60lrlrlrlrrrlrData
  decide +kernel

theorem case60lrlrlrlrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) := by
  apply EmptyBox.test case60lrlrlrlrrrrData
  decide +kernel

theorem case60lrlrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) := by
  apply EmptyBox.test case60lrlrlrrData
  decide +kernel

theorem case60lrlrrllll : EmptyBox (config 8 60) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 3 11172) := by
  apply EmptyBox.test case60lrlrrllllData
  decide +kernel

theorem case60lrlrrlllrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 3 11172) 4 24785) := by
  apply EmptyBox.test case60lrlrrlllrlData
  decide +kernel

theorem case60lrlrrlllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 3 11172) 4 24785) := by
  apply EmptyBox.test case60lrlrrlllrrData
  decide +kernel

theorem case60lrlrrllrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) := by
  apply EmptyBox.test case60lrlrrllrllData
  decide +kernel

theorem case60lrlrrllrlrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) 2 11862) := by
  apply EmptyBox.test case60lrlrrllrlrlllData
  decide +kernel

theorem case60lrlrrllrlrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) 2 11862) := by
  apply EmptyBox.test case60lrlrrllrlrllrData
  decide +kernel

theorem case60lrlrrllrlrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) 3 12037) := by
  apply EmptyBox.test case60lrlrrllrlrlrlData
  decide +kernel

theorem case60lrlrrllrlrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) 3 12037) := by
  apply EmptyBox.test case60lrlrrllrlrlrrData
  decide +kernel

theorem case60lrlrrllrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) := by
  apply EmptyBox.test case60lrlrrllrlrrData
  decide +kernel

theorem case60lrlrrllrrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) := by
  apply EmptyBox.test case60lrlrrllrrllData
  decide +kernel

theorem case60lrlrrllrrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) 2 11862) := by
  apply EmptyBox.test case60lrlrrllrrlrlData
  decide +kernel

theorem case60lrlrrllrrlrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) 2 11862) 5 28138) := by
  apply EmptyBox.test case60lrlrrllrrlrrlData
  decide +kernel

theorem case60lrlrrllrrlrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) 2 11862) 5 28138) := by
  apply EmptyBox.test case60lrlrrllrrlrrrData
  decide +kernel

theorem case60lrlrrllrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) := by
  apply EmptyBox.test case60lrlrrllrrrData
  decide +kernel

theorem case60lrlrrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) := by
  apply EmptyBox.test case60lrlrrlrData
  decide +kernel

theorem case60lrlrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) := by
  apply EmptyBox.test case60lrlrrrData
  decide +kernel

theorem case60lrr : EmptyBox (config 8 60) (setLo (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) := by
  apply EmptyBox.test case60lrrData
  decide +kernel

theorem case60r : EmptyBox (config 8 60) (setLo (seed (config 8 60)) 20 19695) := by
  apply EmptyBox.test case60rData
  decide +kernel

theorem case62llllll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) := by
  apply EmptyBox.test case62llllllData
  decide +kernel

theorem case62lllllrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) 3 9503) := by
  apply EmptyBox.test case62lllllrlllData
  decide +kernel

theorem case62lllllrllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) 3 9503) 2 3858) := by
  apply EmptyBox.test case62lllllrllrlData
  decide +kernel

theorem case62lllllrllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) 3 9503) 2 3858) := by
  apply EmptyBox.test case62lllllrllrrData
  decide +kernel
