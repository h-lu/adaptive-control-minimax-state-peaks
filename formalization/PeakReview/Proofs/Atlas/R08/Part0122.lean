module

public import PeakReview.Proofs.Atlas.R08.Part0119
public import PeakReview.Proofs.Atlas.R08.Tests0120
public import PeakReview.Proofs.Atlas.R08.Tests0121
public import PeakReview.Proofs.Atlas.R08.Tests0122

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case60lrllllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) 29 32889) :=
  EmptyBox.join 4 24886 case60lrllllrrl case60lrllllrrr

theorem case60lrllllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) 3 9503) :=
  EmptyBox.join 29 32889 case60lrllllrl case60lrllllrr

theorem case60lrllll : EmptyBox (config 8 60) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) 20 12306) :=
  EmptyBox.join 3 9503 case60lrlllll case60lrllllr

theorem case60lrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 5 19005) :=
  EmptyBox.join 20 12306 case60lrllll case60lrlllr

theorem case60lrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) :=
  EmptyBox.join 5 19005 case60lrlll case60lrllr

theorem case60lrlrlrlrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) 3 11145) :=
  EmptyBox.join 4 28138 case60lrlrlrlrlrrl case60lrlrlrlrlrrr

theorem case60lrlrlrlrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 4 24785) :=
  EmptyBox.join 3 11145 case60lrlrlrlrlrl case60lrlrlrlrlrr

theorem case60lrlrlrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) :=
  EmptyBox.join 4 24785 case60lrlrlrlrll case60lrlrlrlrlr

theorem case60lrlrlrlrrllrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) 29 25821) :=
  EmptyBox.join 5 27614 case60lrlrlrlrrllrrrl case60lrlrlrlrrllrrrr

theorem case60lrlrlrlrrllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) 29 19506) :=
  EmptyBox.join 29 25821 case60lrlrlrlrrllrrl case60lrlrlrlrrllrrr

theorem case60lrlrlrlrrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) 3 12832) :=
  EmptyBox.join 29 19506 case60lrlrlrlrrllrl case60lrlrlrlrrllrr

theorem case60lrlrlrlrrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 13889) :=
  EmptyBox.join 3 12832 case60lrlrlrlrrlll case60lrlrlrlrrllr

theorem case60lrlrlrlrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) :=
  EmptyBox.join 20 13889 case60lrlrlrlrrll case60lrlrlrlrrlr

theorem case60lrlrlrlrrrllrrrrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) 4 24249) :=
  EmptyBox.join 5 29779 case60lrlrlrlrrrllrrrrrrrl case60lrlrlrlrrrllrrrrrrrr

theorem case60lrlrlrlrrrllrrrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) 29 28620) :=
  EmptyBox.join 4 24249 case60lrlrlrlrrrllrrrrrrl case60lrlrlrlrrrllrrrrrrr

theorem case60lrlrlrlrrrllrrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) 3 14593) :=
  EmptyBox.join 29 28620 case60lrlrlrlrrrllrrrrrl case60lrlrlrlrrrllrrrrrr

theorem case60lrlrlrlrrrllrrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) 5 27614) :=
  EmptyBox.join 3 14593 case60lrlrlrlrrrllrrrrl case60lrlrlrlrrrllrrrrr

theorem case60lrlrlrlrrrllrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) 29 25127) :=
  EmptyBox.join 5 27614 case60lrlrlrlrrrllrrrl case60lrlrlrlrrrllrrrr

theorem case60lrlrlrlrrrllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) 29 19506) :=
  EmptyBox.join 29 25127 case60lrlrlrlrrrllrrl case60lrlrlrlrrrllrrr

theorem case60lrlrlrlrrrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) 3 13391) :=
  EmptyBox.join 29 19506 case60lrlrlrlrrrllrl case60lrlrlrlrrrllrr

theorem case60lrlrlrlrrrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) 2 13904) :=
  EmptyBox.join 3 13391 case60lrlrlrlrrrlll case60lrlrlrlrrrllr

theorem case60lrlrlrlrrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) 20 12576) :=
  EmptyBox.join 2 13904 case60lrlrlrlrrrll case60lrlrlrlrrrlr

theorem case60lrlrlrlrrr : EmptyBox (config 8 60) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) 2 12109) :=
  EmptyBox.join 20 12576 case60lrlrlrlrrrl case60lrlrlrlrrrr

theorem case60lrlrlrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) 5 23882) :=
  EmptyBox.join 2 12109 case60lrlrlrlrrl case60lrlrlrlrrr

theorem case60lrlrlrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) 5 17404) :=
  EmptyBox.join 5 23882 case60lrlrlrlrl case60lrlrlrlrr

theorem case60lrlrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) 28 92311) :=
  EmptyBox.join 5 17404 case60lrlrlrll case60lrlrlrlr

theorem case60lrlrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 3 8637) :=
  EmptyBox.join 28 92311 case60lrlrlrl case60lrlrlrr

theorem case60lrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) :=
  EmptyBox.join 3 8637 case60lrlrll case60lrlrlr

theorem case60lrlrrlllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 3 11172) :=
  EmptyBox.join 4 24785 case60lrlrrlllrl case60lrlrrlllrr

theorem case60lrlrrlll : EmptyBox (config 8 60) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) :=
  EmptyBox.join 3 11172 case60lrlrrllll case60lrlrrlllr

theorem case60lrlrrllrlrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) :=
  EmptyBox.join 2 11862 case60lrlrrllrlrlll case60lrlrrllrlrllr

theorem case60lrlrrllrlrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) 4 28138) :=
  EmptyBox.join 3 12037 case60lrlrrllrlrlrl case60lrlrrllrlrlrr

theorem case60lrlrrllrlrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) 29 45892) :=
  EmptyBox.join 4 28138 case60lrlrrllrlrll case60lrlrrllrlrlr

theorem case60lrlrrllrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 4 24785) :=
  EmptyBox.join 29 45892 case60lrlrrllrlrl case60lrlrrllrlrr

theorem case60lrlrrllrl : EmptyBox (config 8 60) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) :=
  EmptyBox.join 4 24785 case60lrlrrllrll case60lrlrrllrlr

theorem case60lrlrrllrrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) 2 11862) :=
  EmptyBox.join 5 28138 case60lrlrrllrrlrrl case60lrlrrllrrlrrr

theorem case60lrlrrllrrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) 3 13176) :=
  EmptyBox.join 2 11862 case60lrlrrllrrlrl case60lrlrrllrrlrr

theorem case60lrlrrllrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) 29 50546) :=
  EmptyBox.join 3 13176 case60lrlrrllrrll case60lrlrrllrrlr

theorem case60lrlrrllrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) 5 24785) :=
  EmptyBox.join 29 50546 case60lrlrrllrrl case60lrlrrllrrr

theorem case60lrlrrllr : EmptyBox (config 8 60) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) 5 19005) :=
  EmptyBox.join 5 24785 case60lrlrrllrl case60lrlrrllrr

theorem case60lrlrrll : EmptyBox (config 8 60) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) 20 12245) :=
  EmptyBox.join 5 19005 case60lrlrrlll case60lrlrrllr

theorem case60lrlrrl : EmptyBox (config 8 60) (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) 29 63848) :=
  EmptyBox.join 20 12245 case60lrlrrll case60lrlrrlr

theorem case60lrlrr : EmptyBox (config 8 60) (setLo (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) 29 32889) :=
  EmptyBox.join 29 63848 case60lrlrrl case60lrlrrr

theorem case60lrlr : EmptyBox (config 8 60) (setLo (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) 2 8588) :=
  EmptyBox.join 29 32889 case60lrlrl case60lrlrr

theorem case60lrl : EmptyBox (config 8 60) (setHi (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) 29 76894) :=
  EmptyBox.join 2 8588 case60lrll case60lrlr

theorem case60lr : EmptyBox (config 8 60) (setLo (setHi (seed (config 8 60)) 20 19695) 4 19005) :=
  EmptyBox.join 29 76894 case60lrl case60lrr

theorem case60l : EmptyBox (config 8 60) (setHi (seed (config 8 60)) 20 19695) :=
  EmptyBox.join 4 19005 case60ll case60lr

theorem case60 : EmptyBox (config 8 60) (seed (config 8 60)) :=
  EmptyBox.join 20 19695 case60l case60r

theorem done60 : rejects (config 8 60) := EmptyBox.done case60

theorem case62lllllrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) 3 9503) :=
  EmptyBox.join 2 3858 case62lllllrllrl case62lllllrllrr

theorem case62lllllrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) 2 7979) :=
  EmptyBox.join 3 9503 case62lllllrlll case62lllllrllr

theorem case62lllllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) 20 8311) :=
  EmptyBox.join 2 7979 case62lllllrll case62lllllrlr

theorem case62lllllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) 4 11023) :=
  EmptyBox.join 20 8311 case62lllllrl case62lllllrr

theorem case62lllll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) 29 81166) :=
  EmptyBox.join 4 11023 case62llllll case62lllllr

theorem case62llll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) 5 19005) :=
  EmptyBox.join 29 81166 case62lllll case62llllr

theorem case62lll : EmptyBox (config 8 62) (setHi (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) 11 20902) :=
  EmptyBox.join 5 19005 case62llll case62lllr

theorem case62ll : EmptyBox (config 8 62) (setHi (setHi (seed (config 8 62)) 20 19421) 4 19005) :=
  EmptyBox.join 11 20902 case62lll case62llr

theorem case62lrllllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) 3 9503) :=
  EmptyBox.join 4 24785 case62lrllllrrl case62lrllllrrr

theorem case62lrllllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) 29 34866) :=
  EmptyBox.join 3 9503 case62lrllllrl case62lrllllrr

theorem case62lrllll : EmptyBox (config 8 62) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 12263) :=
  EmptyBox.join 29 34866 case62lrlllll case62lrllllr

theorem case62lrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) :=
  EmptyBox.join 20 12263 case62lrllll case62lrlllr

theorem case62lrllrlrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 28 88528) :=
  EmptyBox.join 4 24785 case62lrllrlrlll case62lrllrlrllr

theorem case62lrllrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) :=
  EmptyBox.join 28 88528 case62lrllrlrll case62lrllrlrlr

theorem case62lrllrlrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) 29 64322) :=
  EmptyBox.join 4 24785 case62lrllrlrrll case62lrllrlrrlr

theorem case62lrllrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) 29 34866) :=
  EmptyBox.join 29 64322 case62lrllrlrrl case62lrllrlrrr

theorem case62lrllrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) 3 6879) :=
  EmptyBox.join 29 34866 case62lrllrlrl case62lrllrlrr

theorem case62lrllrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) 20 11077) :=
  EmptyBox.join 3 6879 case62lrllrll case62lrllrlr

theorem case62lrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 6881) :=
  EmptyBox.join 20 11077 case62lrllrl case62lrllrr

theorem case62lrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) :=
  EmptyBox.join 2 6881 case62lrlll case62lrllr

theorem case62lrlrrllrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) 2 11503) :=
  EmptyBox.join 3 13988 case62lrlrrllrrlll case62lrlrrllrrllr

theorem case62lrlrrllrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) 20 12299) :=
  EmptyBox.join 2 11503 case62lrlrrllrrll case62lrlrrllrrlr

theorem case62lrlrrllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) 4 24785) :=
  EmptyBox.join 20 12299 case62lrlrrllrrl case62lrlrrllrrr

theorem case62lrlrrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 3 10679) :=
  EmptyBox.join 4 24785 case62lrlrrllrl case62lrlrrllrr

theorem case62lrlrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) :=
  EmptyBox.join 3 10679 case62lrlrrlll case62lrlrrllr

theorem case62lrlrrlrllrrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) 2 11503) :=
  EmptyBox.join 4 28925 case62lrlrrlrllrrrrl case62lrlrrlrllrrrrr

theorem case62lrlrrlrllrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) 29 27190) :=
  EmptyBox.join 2 11503 case62lrlrrlrllrrrl case62lrlrrlrllrrrr

theorem case62lrlrrlrllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) 29 20652) :=
  EmptyBox.join 29 27190 case62lrlrrlrllrrl case62lrlrrlrllrrr

theorem case62lrlrrlrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) 4 26142) :=
  EmptyBox.join 29 20652 case62lrlrrlrllrl case62lrlrrlrllrr

theorem case62lrlrrlrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 12782) :=
  EmptyBox.join 4 26142 case62lrlrrlrlll case62lrlrrlrllr

theorem case62lrlrrlrl : EmptyBox (config 8 62) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) :=
  EmptyBox.join 20 12782 case62lrlrrlrll case62lrlrrlrlr

theorem case62lrlrrlrrlrrrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) 3 14376) :=
  EmptyBox.join 29 30529 case62lrlrrlrrlrrrrlrl case62lrlrrlrrlrrrrlrr

theorem case62lrlrrlrrlrrrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) 2 13938) :=
  EmptyBox.join 3 14376 case62lrlrrlrrlrrrrll case62lrlrrlrrlrrrrlr

theorem case62lrlrrlrrlrrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) 4 23205) :=
  EmptyBox.join 2 13938 case62lrlrrlrrlrrrrl case62lrlrrlrrlrrrrr

theorem case62lrlrrlrrlrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) 2 12167) :=
  EmptyBox.join 4 23205 case62lrlrrlrrlrrrl case62lrlrrlrrlrrrr

theorem case62lrlrrlrrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) 29 27389) :=
  EmptyBox.join 2 12167 case62lrlrrlrrlrrl case62lrlrrlrrlrrr

theorem case62lrlrrlrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) 29 20652) :=
  EmptyBox.join 29 27389 case62lrlrrlrrlrl case62lrlrrlrrlrr

theorem case62lrlrrlrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) 20 13674) :=
  EmptyBox.join 29 20652 case62lrlrrlrrll case62lrlrrlrrlr

theorem case62lrlrrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) 5 27931) :=
  EmptyBox.join 20 13674 case62lrlrrlrrl case62lrlrrlrrr

theorem case62lrlrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 5 24014) :=
  EmptyBox.join 5 27931 case62lrlrrlrl case62lrlrrlrr

theorem case62lrlrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) :=
  EmptyBox.join 5 24014 case62lrlrrll case62lrlrrlr

theorem case62lrlrrrlllrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) 29 45694) :=
  EmptyBox.join 2 9453 case62lrlrrrlllrrlll case62lrlrrrlllrrllr

theorem case62lrlrrrlllrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) 2 11503) :=
  EmptyBox.join 29 45694 case62lrlrrrlllrrll case62lrlrrrlllrrlr

theorem case62lrlrrrlllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) 3 10490) :=
  EmptyBox.join 2 11503 case62lrlrrrlllrrl case62lrlrrrlllrrr

theorem case62lrlrrrlllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 4 24785) :=
  EmptyBox.join 3 10490 case62lrlrrrlllrl case62lrlrrrlllrr

theorem case62lrlrrrlll : EmptyBox (config 8 62) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) :=
  EmptyBox.join 4 24785 case62lrlrrrllll case62lrlrrrlllr

theorem case62lrlrrrllrrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) 2 11503) :=
  EmptyBox.join 5 27515 case62lrlrrrllrrlrl case62lrlrrrllrrlrr

theorem case62lrlrrrllrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) 29 53044) :=
  EmptyBox.join 2 11503 case62lrlrrrllrrll case62lrlrrrllrrlr

theorem case62lrlrrrllrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) 3 12375) :=
  EmptyBox.join 29 53044 case62lrlrrrllrrl case62lrlrrrllrrr

theorem case62lrlrrrllr : EmptyBox (config 8 62) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) 5 23711) :=
  EmptyBox.join 3 12375 case62lrlrrrllrl case62lrlrrrllrr

theorem case62lrlrrrll : EmptyBox (config 8 62) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) 20 11551) :=
  EmptyBox.join 5 23711 case62lrlrrrlll case62lrlrrrllr

theorem case62lrlrrrl : EmptyBox (config 8 62) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) 29 60647) :=
  EmptyBox.join 20 11551 case62lrlrrrll case62lrlrrrlr

theorem case62lrlrrr : EmptyBox (config 8 62) (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) 29 34866) :=
  EmptyBox.join 29 60647 case62lrlrrrl case62lrlrrrr

theorem case62lrlrr : EmptyBox (config 8 62) (setLo (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) 2 7968) :=
  EmptyBox.join 29 34866 case62lrlrrl case62lrlrrr

theorem case62lrlr : EmptyBox (config 8 62) (setLo (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) 5 17153) :=
  EmptyBox.join 2 7968 case62lrlrl case62lrlrr

theorem case62lrl : EmptyBox (config 8 62) (setHi (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) 29 81600) :=
  EmptyBox.join 5 17153 case62lrll case62lrlr

theorem case62lr : EmptyBox (config 8 62) (setLo (setHi (seed (config 8 62)) 20 19421) 4 19005) :=
  EmptyBox.join 29 81600 case62lrl case62lrr

theorem case62l : EmptyBox (config 8 62) (setHi (seed (config 8 62)) 20 19421) :=
  EmptyBox.join 4 19005 case62ll case62lr

theorem case62 : EmptyBox (config 8 62) (seed (config 8 62)) :=
  EmptyBox.join 20 19421 case62l case62r

theorem done62 : rejects (config 8 62) := EmptyBox.done case62

theorem case63llr : EmptyBox (config 8 63) (setLo (setHi (setHi (seed (config 8 63)) 4 19005) 5 14638) 4 10686) :=
  EmptyBox.join 5 8490 case63llrl case63llrr

theorem case63ll : EmptyBox (config 8 63) (setHi (setHi (seed (config 8 63)) 4 19005) 5 14638) :=
  EmptyBox.join 4 10686 case63lll case63llr

theorem case63l : EmptyBox (config 8 63) (setHi (seed (config 8 63)) 4 19005) :=
  EmptyBox.join 5 14638 case63ll case63lr

theorem case63rlllll : EmptyBox (config 8 63) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25378) :=
  EmptyBox.join 5 6116 case63rllllll case63rlllllr

theorem case63rllll : EmptyBox (config 8 63) (setHi (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) :=
  EmptyBox.join 4 25378 case63rlllll case63rllllr

theorem case63rlllrrrl : EmptyBox (config 8 63) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) 29 32722) :=
  EmptyBox.join 5 14367 case63rlllrrrll case63rlllrrrlr

theorem case63rlllrrr : EmptyBox (config 8 63) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) 29 21086) :=
  EmptyBox.join 29 32722 case63rlllrrrl case63rlllrrrr

theorem case63rlllrr : EmptyBox (config 8 63) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) 4 25676) :=
  EmptyBox.join 29 21086 case63rlllrrl case63rlllrrr

theorem case63rlllr : EmptyBox (config 8 63) (setLo (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) 5 10544) :=
  EmptyBox.join 4 25676 case63rlllrl case63rlllrr

theorem case63rlll : EmptyBox (config 8 63) (setHi (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) :=
  EmptyBox.join 5 10544 case63rllll case63rlllr

theorem case63rll : EmptyBox (config 8 63) (setHi (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) :=
  EmptyBox.join 29 48790 case63rlll case63rllr

theorem case63rl : EmptyBox (config 8 63) (setHi (setLo (seed (config 8 63)) 4 19005) 5 19005) :=
  EmptyBox.join 20 14060 case63rll case63rlr

theorem case63rrll : EmptyBox (config 8 63) (setHi (setHi (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) 29 48790) :=
  EmptyBox.join 29 21086 case63rrlll case63rrllr

theorem case63rrl : EmptyBox (config 8 63) (setHi (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) 20 14060) :=
  EmptyBox.join 29 48790 case63rrll case63rrlr

theorem case63rr : EmptyBox (config 8 63) (setLo (setLo (seed (config 8 63)) 4 19005) 5 19005) :=
  EmptyBox.join 20 14060 case63rrl case63rrr

theorem case63r : EmptyBox (config 8 63) (setLo (seed (config 8 63)) 4 19005) :=
  EmptyBox.join 5 19005 case63rl case63rr

theorem case63 : EmptyBox (config 8 63) (seed (config 8 63)) :=
  EmptyBox.join 4 19005 case63l case63r

theorem done63 : rejects (config 8 63) := EmptyBox.done case63

theorem checked (j : Fin 64) (h : allowed (config 8 j.val)) : rejects (config 8 j.val) := by
  fin_cases j
  · exact done00
  · exact done01
  · contradiction
  · exact done03
  · exact done04
  · contradiction
  · exact done06
  · exact done07
  · contradiction
  · contradiction
  · contradiction
  · exact done11
  · contradiction
  · contradiction
  · contradiction
  · exact done15
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done20
  · contradiction
  · exact done22
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done30
  · exact done31
  · exact done32
  · exact done33
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done41
  · contradiction
  · exact done43
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · exact done52
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · exact done57
  · contradiction
  · exact done59
  · exact done60
  · contradiction
  · exact done62
  · exact done63
