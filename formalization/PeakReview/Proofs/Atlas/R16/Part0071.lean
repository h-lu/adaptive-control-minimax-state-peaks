module

public import PeakReview.Proofs.Atlas.R16.Part0059
public import PeakReview.Proofs.Atlas.R16.Tests0060
public import PeakReview.Proofs.Atlas.R16.Tests0061
public import PeakReview.Proofs.Atlas.R16.Tests0062
public import PeakReview.Proofs.Atlas.R16.Tests0063
public import PeakReview.Proofs.Atlas.R16.Tests0064
public import PeakReview.Proofs.Atlas.R16.Tests0065
public import PeakReview.Proofs.Atlas.R16.Tests0066
public import PeakReview.Proofs.Atlas.R16.Tests0067
public import PeakReview.Proofs.Atlas.R16.Tests0068
public import PeakReview.Proofs.Atlas.R16.Tests0069
public import PeakReview.Proofs.Atlas.R16.Tests0070
public import PeakReview.Proofs.Atlas.R16.Tests0071

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case33llllllrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 28 82452) 3 24075) 29 78693) :=
  EmptyBox.join 5 12722 case33llllllrlllll case33llllllrllllr

theorem case33llllllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 28 82452) 3 24075) :=
  EmptyBox.join 29 78693 case33llllllrllll case33llllllrlllr

theorem case33llllllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 28 82452) :=
  EmptyBox.join 3 24075 case33llllllrlll case33llllllrllr

theorem case33llllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) :=
  EmptyBox.join 28 82452 case33llllllrll case33llllllrlr

theorem case33llllllrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 28 83144) 5 12722) :=
  EmptyBox.join 4 14379 case33llllllrrlllrl case33llllllrrlllrr

theorem case33llllllrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 28 83144) :=
  EmptyBox.join 5 12722 case33llllllrrllll case33llllllrrlllr

theorem case33llllllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) :=
  EmptyBox.join 28 83144 case33llllllrrlll case33llllllrrllr

theorem case33llllllrrlrrllrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) 3 19128) 28 56363) 19 8322) 29 41317) 2 22717) :=
  EmptyBox.join 5 16981 case33llllllrrlrrllrllllrl case33llllllrrlrrllrllllrr

theorem case33llllllrrlrrllrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) 3 19128) 28 56363) 19 8322) 29 41317) :=
  EmptyBox.join 2 22717 case33llllllrrlrrllrlllll case33llllllrrlrrllrllllr

theorem case33llllllrrlrrllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) 3 19128) 28 56363) 19 8322) :=
  EmptyBox.join 29 41317 case33llllllrrlrrllrllll case33llllllrrlrrllrlllr

theorem case33llllllrrlrrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) 3 19128) 28 56363) :=
  EmptyBox.join 19 8322 case33llllllrrlrrllrlll case33llllllrrlrrllrllr

theorem case33llllllrrlrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) 3 19128) :=
  EmptyBox.join 28 56363 case33llllllrrlrrllrll case33llllllrrlrrllrlr

theorem case33llllllrrlrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) 5 15515) :=
  EmptyBox.join 3 19128 case33llllllrrlrrllrl case33llllllrrlrrllrr

theorem case33llllllrrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) :=
  EmptyBox.join 5 15515 case33llllllrrlrrlll case33llllllrrlrrllr

theorem case33llllllrrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) 4 13652) :=
  EmptyBox.join 29 41317 case33llllllrrlrrlrl case33llllllrrlrrlrr

theorem case33llllllrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) 3 22918) :=
  EmptyBox.join 4 13652 case33llllllrrlrrll case33llllllrrlrrlr

theorem case33llllllrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) 5 12988) :=
  EmptyBox.join 3 22918 case33llllllrrlrrl case33llllllrrlrrr

theorem case33llllllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) 2 20844) :=
  EmptyBox.join 5 12988 case33llllllrrlrl case33llllllrrlrr

theorem case33llllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) 29 70495) :=
  EmptyBox.join 2 20844 case33llllllrrll case33llllllrrlr

theorem case33llllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) 4 9776) :=
  EmptyBox.join 29 70495 case33llllllrrl case33llllllrrr

theorem case33llllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 5 8173) :=
  EmptyBox.join 4 9776 case33llllllrl case33llllllrr

theorem case33llllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) :=
  EmptyBox.join 5 8173 case33lllllll case33llllllr

theorem case33lllllrlrlrrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) 4 12773) 3 20079) 2 20844) 3 17936) 5 9933) :=
  EmptyBox.join 4 15390 case33lllllrlrlrrlrlrl case33lllllrlrlrrlrlrr

theorem case33lllllrlrlrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) 4 12773) 3 20079) 2 20844) 3 17936) :=
  EmptyBox.join 5 9933 case33lllllrlrlrrlrll case33lllllrlrlrrlrlr

theorem case33lllllrlrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) 4 12773) 3 20079) 2 20844) :=
  EmptyBox.join 3 17936 case33lllllrlrlrrlrl case33lllllrlrlrrlrr

theorem case33lllllrlrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) 4 12773) 3 20079) :=
  EmptyBox.join 2 20844 case33lllllrlrlrrll case33lllllrlrlrrlr

theorem case33lllllrlrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) 4 12773) :=
  EmptyBox.join 3 20079 case33lllllrlrlrrl case33lllllrlrlrrr

theorem case33lllllrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) 5 5711) :=
  EmptyBox.join 4 12773 case33lllllrlrlrl case33lllllrlrlrr

theorem case33lllllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) 3 22203) :=
  EmptyBox.join 5 5711 case33lllllrlrll case33lllllrlrlr

theorem case33lllllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) 4 8261) :=
  EmptyBox.join 3 22203 case33lllllrlrl case33lllllrlrr

theorem case33lllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) 29 80461) :=
  EmptyBox.join 4 8261 case33lllllrll case33lllllrlr

theorem case33lllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 20 4415) :=
  EmptyBox.join 29 80461 case33lllllrl case33lllllrr

theorem case33lllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) :=
  EmptyBox.join 20 4415 case33llllll case33lllllr

theorem case33llllrllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 28 73658) 20 4742) 5 5441) 29 78836) :=
  EmptyBox.join 2 28639 case33llllrllllrll case33llllrllllrlr

theorem case33llllrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 28 73658) 20 4742) 5 5441) :=
  EmptyBox.join 29 78836 case33llllrllllrl case33llllrllllrr

theorem case33llllrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 28 73658) 20 4742) :=
  EmptyBox.join 5 5441 case33llllrlllll case33llllrllllr

theorem case33llllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 28 73658) :=
  EmptyBox.join 20 4742 case33llllrllll case33llllrlllr

theorem case33llllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) :=
  EmptyBox.join 28 73658 case33llllrlll case33llllrllr

theorem case33llllrlrlllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 5 14017) 4 5396) :=
  EmptyBox.join 2 26437 case33llllrlrlllllrl case33llllrlrlllllrr

theorem case33llllrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 5 14017) :=
  EmptyBox.join 4 5396 case33llllrlrllllll case33llllrlrlllllr

theorem case33llllrlrllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 5 14017) 4 3357) 5 16112) :=
  EmptyBox.join 2 26652 case33llllrlrllllrrll case33llllrlrllllrrlr

theorem case33llllrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 5 14017) 4 3357) :=
  EmptyBox.join 5 16112 case33llllrlrllllrrl case33llllrlrllllrrr

theorem case33llllrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 5 14017) :=
  EmptyBox.join 4 3357 case33llllrlrllllrl case33llllrlrllllrr

theorem case33llllrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) :=
  EmptyBox.join 5 14017 case33llllrlrlllll case33llllrlrllllr

theorem case33llllrlrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) 11 21293) :=
  EmptyBox.join 5 15220 case33llllrlrlllrll case33llllrlrlllrlr

theorem case33llllrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) 2 28520) :=
  EmptyBox.join 11 21293 case33llllrlrlllrl case33llllrlrlllrr

theorem case33llllrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) 28 53346) :=
  EmptyBox.join 2 28520 case33llllrlrllll case33llllrlrlllr

theorem case33llllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) :=
  EmptyBox.join 28 53346 case33llllrlrlll case33llllrlrllr

theorem case33llllrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) 29 49756) :=
  EmptyBox.join 5 14233 case33llllrlrlrl case33llllrlrlrr

theorem case33llllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) 3 23265) :=
  EmptyBox.join 29 49756 case33llllrlrll case33llllrlrlr

theorem case33llllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 5 9994) :=
  EmptyBox.join 3 23265 case33llllrlrl case33llllrlrr

theorem case33llllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) :=
  EmptyBox.join 5 9994 case33llllrll case33llllrlr

theorem case33llllrrlrllllrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 3 19572) 19 7513) 5 16646) 1 6467) :=
  EmptyBox.join 4 11231 case33llllrrlrllllrlllrrl case33llllrrlrllllrlllrrr

theorem case33llllrrlrllllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 3 19572) 19 7513) 5 16646) :=
  EmptyBox.join 1 6467 case33llllrrlrllllrlllrl case33llllrrlrllllrlllrr

theorem case33llllrrlrllllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 3 19572) 19 7513) :=
  EmptyBox.join 5 16646 case33llllrrlrllllrllll case33llllrrlrllllrlllr

theorem case33llllrrlrllllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 3 19572) :=
  EmptyBox.join 19 7513 case33llllrrlrllllrlll case33llllrrlrllllrllr

theorem case33llllrrlrllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) :=
  EmptyBox.join 3 19572 case33llllrrlrllllrll case33llllrrlrllllrlr

theorem case33llllrrlrllllrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 19 8147) 3 19572) 1 4932) :=
  EmptyBox.join 4 11014 case33llllrrlrllllrrllrl case33llllrrlrllllrrllrr

theorem case33llllrrlrllllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 19 8147) 3 19572) :=
  EmptyBox.join 1 4932 case33llllrrlrllllrrlll case33llllrrlrllllrrllr

theorem case33llllrrlrllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) 19 8147) :=
  EmptyBox.join 3 19572 case33llllrrlrllllrrll case33llllrrlrllllrrlr

theorem case33llllrrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) 2 25962) :=
  EmptyBox.join 19 8147 case33llllrrlrllllrrl case33llllrrlrllllrrr

theorem case33llllrrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) 5 14918) :=
  EmptyBox.join 2 25962 case33llllrrlrllllrl case33llllrrlrllllrr

theorem case33llllrrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) 4 13378) :=
  EmptyBox.join 5 14918 case33llllrrlrlllll case33llllrrlrllllr

theorem case33llllrrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) 2 27725) :=
  EmptyBox.join 4 13378 case33llllrrlrllll case33llllrrlrlllr

theorem case33llllrrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 3 23975) :=
  EmptyBox.join 2 27725 case33llllrrlrlll case33llllrrlrllr

theorem case33llllrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) :=
  EmptyBox.join 3 23975 case33llllrrlrll case33llllrrlrlr

theorem case33llllrrlrrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 29 68506) 2 27725) 4 13378) 5 14986) 3 21195) :=
  EmptyBox.join 4 11014 case33llllrrlrrlllrll case33llllrrlrrlllrlr

theorem case33llllrrlrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 29 68506) 2 27725) 4 13378) 5 14986) :=
  EmptyBox.join 3 21195 case33llllrrlrrlllrl case33llllrrlrrlllrr

theorem case33llllrrlrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 29 68506) 2 27725) 4 13378) :=
  EmptyBox.join 5 14986 case33llllrrlrrllll case33llllrrlrrlllr

theorem case33llllrrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 29 68506) 2 27725) :=
  EmptyBox.join 4 13378 case33llllrrlrrlll case33llllrrlrrllr

theorem case33llllrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) 29 68506) :=
  EmptyBox.join 2 27725 case33llllrrlrrll case33llllrrlrrlr

theorem case33llllrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) 29 43585) :=
  EmptyBox.join 29 68506 case33llllrrlrrl case33llllrrlrrr

theorem case33llllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) 5 11023) :=
  EmptyBox.join 29 43585 case33llllrrlrl case33llllrrlrr

theorem case33llllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) 29 79392) :=
  EmptyBox.join 5 11023 case33llllrrll case33llllrrlr

theorem case33llllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) 4 9303) :=
  EmptyBox.join 29 79392 case33llllrrl case33llllrrr

theorem case33llllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 2 24073) :=
  EmptyBox.join 4 9303 case33llllrl case33llllrr

theorem case33llll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) :=
  EmptyBox.join 2 24073 case33lllll case33llllr

theorem case33lllrlllllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 3 25564) 2 19626) 5 24785) 4 4005) :=
  EmptyBox.join 2 23257 case33lllrlllllrlrl case33lllrlllllrlrr

theorem case33lllrlllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 3 25564) 2 19626) 5 24785) :=
  EmptyBox.join 4 4005 case33lllrlllllrll case33lllrlllllrlr

theorem case33lllrlllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 3 25564) 2 19626) :=
  EmptyBox.join 5 24785 case33lllrlllllrl case33lllrlllllrr

theorem case33lllrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 3 25564) :=
  EmptyBox.join 2 19626 case33lllrllllll case33lllrlllllr

theorem case33lllrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) :=
  EmptyBox.join 3 25564 case33lllrlllll case33lllrllllr

theorem case33lllrlllrlllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) 2 29288) 3 19573) 20 6849) :=
  EmptyBox.join 2 27723 case33lllrlllrlllrllll case33lllrlllrlllrlllr

theorem case33lllrlllrlllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) 2 29288) 3 19573) :=
  EmptyBox.join 20 6849 case33lllrlllrlllrlll case33lllrlllrlllrllr

theorem case33lllrlllrlllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) 2 29288) 3 19573) 20 6187) :=
  EmptyBox.join 2 27836 case33lllrlllrlllrlrll case33lllrlllrlllrlrlr

theorem case33lllrlllrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) 2 29288) 3 19573) :=
  EmptyBox.join 20 6187 case33lllrlllrlllrlrl case33lllrlllrlllrlrr

theorem case33lllrlllrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) 2 29288) :=
  EmptyBox.join 3 19573 case33lllrlllrlllrll case33lllrlllrlllrlr

theorem case33lllrlllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 6393) :=
  EmptyBox.join 2 29288 case33lllrlllrlllrl case33lllrlllrlllrr

theorem case33lllrlllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) :=
  EmptyBox.join 4 6393 case33lllrlllrllll case33lllrlllrlllr

theorem case33lllrlllrllrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 3410) 2 29192) 4 7826) 29 28728) :=
  EmptyBox.join 29 38599 case33lllrlllrllrrlrrl case33lllrlllrllrrlrrr

theorem case33lllrlllrllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 3410) 2 29192) 4 7826) :=
  EmptyBox.join 29 28728 case33lllrlllrllrrlrl case33lllrlllrllrrlrr

theorem case33lllrlllrllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 3410) 2 29192) :=
  EmptyBox.join 4 7826 case33lllrlllrllrrll case33lllrlllrllrrlr

theorem case33lllrlllrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) 4 3410) :=
  EmptyBox.join 2 29192 case33lllrlllrllrrl case33lllrlllrllrrr

theorem case33lllrlllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 5 22683) :=
  EmptyBox.join 4 3410 case33lllrlllrllrl case33lllrlllrllrr

theorem case33lllrlllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) :=
  EmptyBox.join 5 22683 case33lllrlllrlll case33lllrlllrllr

theorem case33lllrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) :=
  EmptyBox.join 3 23265 case33lllrlllrll case33lllrlllrlr

theorem case33lllrlllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) 4 3264) :=
  EmptyBox.join 2 29558 case33lllrlllrrlrl case33lllrlllrrlrr

theorem case33lllrlllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) 3 23265) :=
  EmptyBox.join 4 3264 case33lllrlllrrll case33lllrlllrrlr

theorem case33lllrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) 5 26246) :=
  EmptyBox.join 3 23265 case33lllrlllrrl case33lllrlllrrr

theorem case33lllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) 2 25887) :=
  EmptyBox.join 5 26246 case33lllrlllrl case33lllrlllrr

theorem case33lllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 28 61442) :=
  EmptyBox.join 2 25887 case33lllrllll case33lllrlllr

theorem case33lllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 28 61442 case33lllrlll case33lllrllr

theorem case33lllrlrlllllllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 28 70341) 19 11912) 1 9503) :=
  EmptyBox.join 4 15653 case33lllrlrlllllllllrl case33lllrlrlllllllllrr

theorem case33lllrlrlllllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 28 70341) 19 11912) :=
  EmptyBox.join 1 9503 case33lllrlrllllllllll case33lllrlrlllllllllr

theorem case33lllrlrllllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 28 70341) :=
  EmptyBox.join 19 11912 case33lllrlrlllllllll case33lllrlrllllllllr

theorem case33lllrlrlllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) :=
  EmptyBox.join 28 70341 case33lllrlrllllllll case33lllrlrlllllllr

theorem case33lllrlrllllllrrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) 2 19581) 3 18605) 28 55522) 19 12749) 29 28728) :=
  EmptyBox.join 2 20924 case33lllrlrllllllrrrlllrl case33lllrlrllllllrrrlllrr

theorem case33lllrlrllllllrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) 2 19581) 3 18605) 28 55522) 19 12749) :=
  EmptyBox.join 29 28728 case33lllrlrllllllrrrllll case33lllrlrllllllrrrlllr

theorem case33lllrlrllllllrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) 2 19581) 3 18605) 28 55522) :=
  EmptyBox.join 19 12749 case33lllrlrllllllrrrlll case33lllrlrllllllrrrllr

theorem case33lllrlrllllllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) 2 19581) 3 18605) :=
  EmptyBox.join 28 55522 case33lllrlrllllllrrrll case33lllrlrllllllrrrlr

theorem case33lllrlrllllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) 2 19581) :=
  EmptyBox.join 3 18605 case33lllrlrllllllrrrl case33lllrlrllllllrrrr

theorem case33lllrlrllllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) 1 5357) :=
  EmptyBox.join 2 19581 case33lllrlrllllllrrl case33lllrlrllllllrrr

theorem case33lllrlrllllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) 5 21494) :=
  EmptyBox.join 1 5357 case33lllrlrllllllrl case33lllrlrllllllrr

theorem case33lllrlrllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 3 21671) :=
  EmptyBox.join 5 21494 case33lllrlrlllllll case33lllrlrllllllr

theorem case33lllrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) :=
  EmptyBox.join 3 21671 case33lllrlrllllll case33lllrlrlllllr

theorem case33lllrlrllllrlllrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) 20 6988) 1 7828) 29 28728) 29 40364) 19 7595) :=
  EmptyBox.join 4 12708 case33lllrlrllllrlllrlrrlll case33lllrlrllllrlllrlrrllr

theorem case33lllrlrllllrlllrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) 20 6988) 1 7828) 29 28728) 29 40364) :=
  EmptyBox.join 19 7595 case33lllrlrllllrlllrlrrll case33lllrlrllllrlllrlrrlr

theorem case33lllrlrllllrlllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) 20 6988) 1 7828) 29 28728) :=
  EmptyBox.join 29 40364 case33lllrlrllllrlllrlrrl case33lllrlrllllrlllrlrrr

theorem case33lllrlrllllrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) 20 6988) 1 7828) :=
  EmptyBox.join 29 28728 case33lllrlrllllrlllrlrl case33lllrlrllllrlllrlrr

theorem case33lllrlrllllrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) 20 6988) :=
  EmptyBox.join 1 7828 case33lllrlrllllrlllrll case33lllrlrllllrlllrlr

theorem case33lllrlrllllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 2 24103) :=
  EmptyBox.join 20 6988 case33lllrlrllllrlllrl case33lllrlrllllrlllrr

theorem case33lllrlrllllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) :=
  EmptyBox.join 2 24103 case33lllrlrllllrllll case33lllrlrllllrlllr

theorem case33lllrlrllllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) :=
  EmptyBox.join 3 19558 case33lllrlrllllrlll case33lllrlrllllrllr

theorem case33lllrlrllllrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) 1 5960) :=
  EmptyBox.join 29 28728 case33lllrlrllllrlrllllrl case33lllrlrllllrlrllllrr

theorem case33lllrlrllllrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) :=
  EmptyBox.join 1 5960 case33lllrlrllllrlrlllll case33lllrlrllllrlrllllr

theorem case33lllrlrllllrlrlllrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) 1 6600) 29 28728) 29 39405) :=
  EmptyBox.join 5 23087 case33lllrlrllllrlrlllrrrrl case33lllrlrllllrlrlllrrrrr

theorem case33lllrlrllllrlrlllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) 1 6600) 29 28728) :=
  EmptyBox.join 29 39405 case33lllrlrllllrlrlllrrrl case33lllrlrllllrlrlllrrrr

theorem case33lllrlrllllrlrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) 1 6600) :=
  EmptyBox.join 29 28728 case33lllrlrllllrlrlllrrl case33lllrlrllllrlrlllrrr

theorem case33lllrlrllllrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) 2 24211) :=
  EmptyBox.join 1 6600 case33lllrlrllllrlrlllrl case33lllrlrllllrlrlllrr

theorem case33lllrlrllllrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) 28 46203) :=
  EmptyBox.join 2 24211 case33lllrlrllllrlrllll case33lllrlrllllrlrlllr

theorem case33lllrlrllllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) 19 12258) :=
  EmptyBox.join 28 46203 case33lllrlrllllrlrlll case33lllrlrllllrlrllr

theorem case33lllrlrllllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) 3 19558) :=
  EmptyBox.join 19 12258 case33lllrlrllllrlrll case33lllrlrllllrlrlr

theorem case33lllrlrllllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 5 21598) :=
  EmptyBox.join 3 19558 case33lllrlrllllrlrl case33lllrlrllllrlrr

theorem case33lllrlrllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) :=
  EmptyBox.join 5 21598 case33lllrlrllllrll case33lllrlrllllrlr

theorem case33lllrlrllllrrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 6881) 29 28728) :=
  EmptyBox.join 4 16452 case33lllrlrllllrrlllrrl case33lllrlrllllrrlllrrr

theorem case33lllrlrllllrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 6881) :=
  EmptyBox.join 29 28728 case33lllrlrllllrrlllrl case33lllrlrllllrrlllrr

theorem case33lllrlrllllrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) :=
  EmptyBox.join 1 6881 case33lllrlrllllrrllll case33lllrlrllllrrlllr

theorem case33lllrlrllllrrllrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 5357) 29 28728) 29 40010) 5 22937) :=
  EmptyBox.join 2 23121 case33lllrlrllllrrllrrrlrl case33lllrlrllllrrllrrrlrr

theorem case33lllrlrllllrrllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 5357) 29 28728) 29 40010) :=
  EmptyBox.join 5 22937 case33lllrlrllllrrllrrrll case33lllrlrllllrrllrrrlr

theorem case33lllrlrllllrrllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 5357) 29 28728) :=
  EmptyBox.join 29 40010 case33lllrlrllllrrllrrrl case33lllrlrllllrrllrrrr

theorem case33lllrlrllllrrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) 1 5357) :=
  EmptyBox.join 29 28728 case33lllrlrllllrrllrrl case33lllrlrllllrrllrrr

theorem case33lllrlrllllrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 5 21494) :=
  EmptyBox.join 1 5357 case33lllrlrllllrrllrl case33lllrlrllllrrllrr

theorem case33lllrlrllllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) :=
  EmptyBox.join 5 21494 case33lllrlrllllrrlll case33lllrlrllllrrllr

theorem case33lllrlrllllrrlrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 29 28728) 5 21916) 1 5725) 29 39266) :=
  EmptyBox.join 4 16452 case33lllrlrllllrrlrrrrll case33lllrlrllllrrlrrrrlr

theorem case33lllrlrllllrrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 29 28728) 5 21916) 1 5725) :=
  EmptyBox.join 29 39266 case33lllrlrllllrrlrrrrl case33lllrlrllllrrlrrrrr

theorem case33lllrlrllllrrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 29 28728) 5 21916) :=
  EmptyBox.join 1 5725 case33lllrlrllllrrlrrrl case33lllrlrllllrrlrrrr

theorem case33lllrlrllllrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) 29 28728) :=
  EmptyBox.join 5 21916 case33lllrlrllllrrlrrl case33lllrlrllllrrlrrr

theorem case33lllrlrllllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) 2 24015) :=
  EmptyBox.join 29 28728 case33lllrlrllllrrlrl case33lllrlrllllrrlrr

theorem case33lllrlrllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) 3 19558) :=
  EmptyBox.join 2 24015 case33lllrlrllllrrll case33lllrlrllllrrlr

theorem case33lllrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) 4 14603) :=
  EmptyBox.join 3 19558 case33lllrlrllllrrl case33lllrlrllllrrr

theorem case33lllrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) 2 21896) :=
  EmptyBox.join 4 14603 case33lllrlrllllrl case33lllrlrllllrr

theorem case33lllrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 23942) :=
  EmptyBox.join 2 21896 case33lllrlrlllll case33lllrlrllllr

theorem case33lllrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) :=
  EmptyBox.join 3 23942 case33lllrlrllll case33lllrlrlllr

theorem case33lllrlrllrlrllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) 5 28222) 28 58645) 2 18063) 3 18405) :=
  EmptyBox.join 2 20286 case33lllrlrllrlrllllrll case33lllrlrllrlrllllrlr

theorem case33lllrlrllrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) 5 28222) 28 58645) 2 18063) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrllllrl case33lllrlrllrlrllllrr

theorem case33lllrlrllrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) 5 28222) 28 58645) :=
  EmptyBox.join 2 18063 case33lllrlrllrlrlllll case33lllrlrllrlrllllr

theorem case33lllrlrllrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) 5 28222) :=
  EmptyBox.join 28 58645 case33lllrlrllrlrllll case33lllrlrllrlrlllr

theorem case33lllrlrllrlrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) 5 28222) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrllrl case33lllrlrllrlrllrr

theorem case33lllrlrllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 19 14602) :=
  EmptyBox.join 5 28222 case33lllrlrllrlrlll case33lllrlrllrlrllr

theorem case33lllrlrllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) :=
  EmptyBox.join 19 14602 case33lllrlrllrlrll case33lllrlrllrlrlr

theorem case33lllrlrllrlrrllllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) 4 15653) 20 4415) 5 26632) :=
  EmptyBox.join 2 23007 case33lllrlrllrlrrllllrrrll case33lllrlrllrlrrllllrrrlr

theorem case33lllrlrllrlrrllllrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) 4 15653) 20 4415) 5 26632) :=
  EmptyBox.join 2 22957 case33lllrlrllrlrrllllrrrrl case33lllrlrllrlrrllllrrrrr

theorem case33lllrlrllrlrrllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) 4 15653) 20 4415) :=
  EmptyBox.join 5 26632 case33lllrlrllrlrrllllrrrl case33lllrlrllrlrrllllrrrr

theorem case33lllrlrllrlrrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) 4 15653) :=
  EmptyBox.join 20 4415 case33lllrlrllrlrrllllrrl case33lllrlrllrlrrllllrrr

theorem case33lllrlrllrlrrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) :=
  EmptyBox.join 4 15653 case33lllrlrllrlrrllllrl case33lllrlrllrlrrllllrr

theorem case33lllrlrllrlrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) :=
  EmptyBox.join 29 28728 case33lllrlrllrlrrlllll case33lllrlrllrlrrllllr

theorem case33lllrlrllrlrrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) 29 28728) :=
  EmptyBox.join 20 4415 case33lllrlrllrlrrlllrrl case33lllrlrllrlrrlllrrr

theorem case33lllrlrllrlrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) 3 18405) :=
  EmptyBox.join 29 28728 case33lllrlrllrlrrlllrl case33lllrlrllrlrrlllrr

theorem case33lllrlrllrlrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 19 14354) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrrllll case33lllrlrllrlrrlllr

theorem case33lllrlrllrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) :=
  EmptyBox.join 19 14354 case33lllrlrllrlrrlll case33lllrlrllrlrrllr

theorem case33lllrlrllrlrrlrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 19 11181) 4 15653) 3 18405) :=
  EmptyBox.join 5 26587 case33lllrlrllrlrrlrrllrll case33lllrlrllrlrrlrrllrlr

theorem case33lllrlrllrlrrlrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 19 11181) 4 15653) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrrlrrllrl case33lllrlrllrlrrlrrllrr

theorem case33lllrlrllrlrrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 19 11181) :=
  EmptyBox.join 4 15653 case33lllrlrllrlrrlrrlll case33lllrlrllrlrrlrrllr

theorem case33lllrlrllrlrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) :=
  EmptyBox.join 19 11181 case33lllrlrllrlrrlrrll case33lllrlrllrlrrlrrlr

theorem case33lllrlrllrlrrlrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 4 15466) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrrlrrrll case33lllrlrllrlrrlrrrlr

theorem case33lllrlrllrlrrlrrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 4 15466) 20 3462) 3 18405) 19 13752) :=
  EmptyBox.join 4 16952 case33lllrlrllrlrrlrrrrrlll case33lllrlrllrlrrlrrrrrllr

theorem case33lllrlrllrlrrlrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 4 15466) 20 3462) 3 18405) :=
  EmptyBox.join 19 13752 case33lllrlrllrlrrlrrrrrll case33lllrlrllrlrrlrrrrrlr

theorem case33lllrlrllrlrrlrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 4 15466) 20 3462) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrrlrrrrrl case33lllrlrllrlrrlrrrrrr

theorem case33lllrlrllrlrrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) 4 15466) :=
  EmptyBox.join 20 3462 case33lllrlrllrlrrlrrrrl case33lllrlrllrlrrlrrrrr

theorem case33lllrlrllrlrrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) 29 37357) :=
  EmptyBox.join 4 15466 case33lllrlrllrlrrlrrrl case33lllrlrllrlrrlrrrr

theorem case33lllrlrllrlrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) 29 28728) :=
  EmptyBox.join 29 37357 case33lllrlrllrlrrlrrl case33lllrlrllrlrrlrrr

theorem case33lllrlrllrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 2 23997) :=
  EmptyBox.join 29 28728 case33lllrlrllrlrrlrl case33lllrlrllrlrrlrr

theorem case33lllrlrllrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) :=
  EmptyBox.join 2 23997 case33lllrlrllrlrrll case33lllrlrllrlrrlr

theorem case33lllrlrllrlrrrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 19 14602) 28 39287) 4 15653) 20 4477) :=
  EmptyBox.join 5 30463 case33lllrlrllrlrrrllllrrl case33lllrlrllrlrrrllllrrr

theorem case33lllrlrllrlrrrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 19 14602) 28 39287) 4 15653) :=
  EmptyBox.join 20 4477 case33lllrlrllrlrrrllllrl case33lllrlrllrlrrrllllrr

theorem case33lllrlrllrlrrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 19 14602) 28 39287) :=
  EmptyBox.join 4 15653 case33lllrlrllrlrrrlllll case33lllrlrllrlrrrllllr

theorem case33lllrlrllrlrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 19 14602) :=
  EmptyBox.join 28 39287 case33lllrlrllrlrrrllll case33lllrlrllrlrrrlllr

theorem case33lllrlrllrlrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) :=
  EmptyBox.join 19 14602 case33lllrlrllrlrrrlll case33lllrlrllrlrrrllr

theorem case33lllrlrllrlrrrlrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 20 3563) 19 14602) 4 15653) 29 15294) 5 30838) :=
  EmptyBox.join 29 34722 case33lllrlrllrlrrrlrrlrrll case33lllrlrllrlrrrlrrlrrlr

theorem case33lllrlrllrlrrrlrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 20 3563) 19 14602) 4 15653) 29 15294) :=
  EmptyBox.join 5 30838 case33lllrlrllrlrrrlrrlrrl case33lllrlrllrlrrrlrrlrrr

theorem case33lllrlrllrlrrrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 20 3563) 19 14602) 4 15653) :=
  EmptyBox.join 29 15294 case33lllrlrllrlrrrlrrlrl case33lllrlrllrlrrrlrrlrr

theorem case33lllrlrllrlrrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 20 3563) 19 14602) :=
  EmptyBox.join 4 15653 case33lllrlrllrlrrrlrrll case33lllrlrllrlrrrlrrlr

theorem case33lllrlrllrlrrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) 20 3563) :=
  EmptyBox.join 19 14602 case33lllrlrllrlrrrlrrl case33lllrlrllrlrrrlrrr

theorem case33lllrlrllrlrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 2 24071) :=
  EmptyBox.join 20 3563 case33lllrlrllrlrrrlrl case33lllrlrllrlrrrlrr

theorem case33lllrlrllrlrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) :=
  EmptyBox.join 2 24071 case33lllrlrllrlrrrll case33lllrlrllrlrrrlr

theorem case33lllrlrllrlrrrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) 19 14602) 28 36018) :=
  EmptyBox.join 2 24161 case33lllrlrllrlrrrrrllll case33lllrlrllrlrrrrrlllr

theorem case33lllrlrllrlrrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) 19 14602) :=
  EmptyBox.join 28 36018 case33lllrlrllrlrrrrrlll case33lllrlrllrlrrrrrllr

theorem case33lllrlrllrlrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) :=
  EmptyBox.join 19 14602 case33lllrlrllrlrrrrrll case33lllrlrllrlrrrrrlr

theorem case33lllrlrllrlrrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) 2 24066) :=
  EmptyBox.join 5 30246 case33lllrlrllrlrrrrrrll case33lllrlrllrlrrrrrrlr

theorem case33lllrlrllrlrrrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) 2 24066) 29 15998) :=
  EmptyBox.join 5 30492 case33lllrlrllrlrrrrrrrrl case33lllrlrllrlrrrrrrrrr

theorem case33lllrlrllrlrrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) 2 24066) :=
  EmptyBox.join 29 15998 case33lllrlrllrlrrrrrrrl case33lllrlrllrlrrrrrrrr

theorem case33lllrlrllrlrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) 4 15653) :=
  EmptyBox.join 2 24066 case33lllrlrllrlrrrrrrl case33lllrlrllrlrrrrrrr

theorem case33lllrlrllrlrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) 20 4415) :=
  EmptyBox.join 4 15653 case33lllrlrllrlrrrrrl case33lllrlrllrlrrrrrr

theorem case33lllrlrllrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) 3 18405) :=
  EmptyBox.join 20 4415 case33lllrlrllrlrrrrl case33lllrlrllrlrrrrr

theorem case33lllrlrllrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) 5 28420) :=
  EmptyBox.join 3 18405 case33lllrlrllrlrrrl case33lllrlrllrlrrrr

theorem case33lllrlrllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) 2 21896) :=
  EmptyBox.join 5 28420 case33lllrlrllrlrrl case33lllrlrllrlrrr

theorem case33lllrlrllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) 1 8092) :=
  EmptyBox.join 2 21896 case33lllrlrllrlrl case33lllrlrllrlrr

theorem case33lllrlrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) 3 21196) :=
  EmptyBox.join 1 8092 case33lllrlrllrll case33lllrlrllrlr

theorem case33lllrlrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 24930) :=
  EmptyBox.join 3 21196 case33lllrlrllrl case33lllrlrllrr

theorem case33lllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) :=
  EmptyBox.join 5 24930 case33lllrlrlll case33lllrlrllr

theorem case33lllrlrlrlllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 5 21049) :=
  EmptyBox.join 3 18405 case33lllrlrlrlllllrll case33lllrlrlrlllllrlr

theorem case33lllrlrlrlllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 5 21049) :=
  EmptyBox.join 29 40364 case33lllrlrlrlllllrrl case33lllrlrlrlllllrrr

theorem case33lllrlrlrlllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) :=
  EmptyBox.join 5 21049 case33lllrlrlrlllllrl case33lllrlrlrlllllrr

theorem case33lllrlrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) :=
  EmptyBox.join 29 28728 case33lllrlrlrllllll case33lllrlrlrlllllr

theorem case33lllrlrlrllllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 29 38335) 1 7111) :=
  EmptyBox.join 5 24942 case33lllrlrlrllllrrlrl case33lllrlrlrllllrrlrr

theorem case33lllrlrlrllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 29 38335) :=
  EmptyBox.join 1 7111 case33lllrlrlrllllrrll case33lllrlrlrllllrrlr

theorem case33lllrlrlrllllrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 29 38335) 1 7111) 3 18405) :=
  EmptyBox.join 29 43397 case33lllrlrlrllllrrrrrl case33lllrlrlrllllrrrrrr

theorem case33lllrlrlrllllrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 29 38335) 1 7111) :=
  EmptyBox.join 3 18405 case33lllrlrlrllllrrrrl case33lllrlrlrllllrrrrr

theorem case33lllrlrlrllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) 29 38335) :=
  EmptyBox.join 1 7111 case33lllrlrlrllllrrrl case33lllrlrlrllllrrrr

theorem case33lllrlrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) 29 28728) :=
  EmptyBox.join 29 38335 case33lllrlrlrllllrrl case33lllrlrlrllllrrr

theorem case33lllrlrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 5 22971) :=
  EmptyBox.join 29 28728 case33lllrlrlrllllrl case33lllrlrlrllllrr

theorem case33lllrlrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) :=
  EmptyBox.join 5 22971 case33lllrlrlrlllll case33lllrlrlrllllr

theorem case33lllrlrlrlllrrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 29 19278) 20 3887) 5 23572) 3 18405) 29 28527) :=
  EmptyBox.join 1 7079 case33lllrlrlrlllrrrrlrl case33lllrlrlrlllrrrrlrr

theorem case33lllrlrlrlllrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 29 19278) 20 3887) 5 23572) 3 18405) :=
  EmptyBox.join 29 28527 case33lllrlrlrlllrrrrll case33lllrlrlrlllrrrrlr

theorem case33lllrlrlrlllrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 29 19278) 20 3887) 5 23572) :=
  EmptyBox.join 3 18405 case33lllrlrlrlllrrrrl case33lllrlrlrlllrrrrr

theorem case33lllrlrlrlllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 29 19278) 20 3887) :=
  EmptyBox.join 5 23572 case33lllrlrlrlllrrrl case33lllrlrlrlllrrrr

theorem case33lllrlrlrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) 29 19278) :=
  EmptyBox.join 20 3887 case33lllrlrlrlllrrl case33lllrlrlrlllrrr

theorem case33lllrlrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 4 14375) :=
  EmptyBox.join 29 19278 case33lllrlrlrlllrl case33lllrlrlrlllrr

theorem case33lllrlrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) :=
  EmptyBox.join 4 14375 case33lllrlrlrllll case33lllrlrlrlllr

theorem case33lllrlrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) :=
  EmptyBox.join 2 28777 case33lllrlrlrlll case33lllrlrlrllr

theorem case33lllrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) :=
  EmptyBox.join 3 21196 case33lllrlrlrll case33lllrlrlrlr

theorem case33lllrlrlrrllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) 29 39227) 19 14602) 5 30122) :=
  EmptyBox.join 3 18689 case33lllrlrlrrllrlrlll case33lllrlrlrrllrlrllr

theorem case33lllrlrlrrllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) 29 39227) 19 14602) :=
  EmptyBox.join 5 30122 case33lllrlrlrrllrlrll case33lllrlrlrrllrlrlr

theorem case33lllrlrlrrllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) 29 39227) :=
  EmptyBox.join 19 14602 case33lllrlrlrrllrlrl case33lllrlrlrrllrlrr

theorem case33lllrlrlrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) :=
  EmptyBox.join 29 39227 case33lllrlrlrrllrll case33lllrlrlrrllrlr

theorem case33lllrlrlrrllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) 20 4061) :=
  EmptyBox.join 3 18405 case33lllrlrlrrllrrrl case33lllrlrlrrllrrrr

theorem case33lllrlrlrrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) 4 15435) :=
  EmptyBox.join 20 4061 case33lllrlrlrrllrrl case33lllrlrlrrllrrr

theorem case33lllrlrlrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) 29 28728) :=
  EmptyBox.join 4 15435 case33lllrlrlrrllrl case33lllrlrlrrllrr

theorem case33lllrlrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) 2 28777) :=
  EmptyBox.join 29 28728 case33lllrlrlrrlll case33lllrlrlrrllr

theorem case33lllrlrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) 3 21196) :=
  EmptyBox.join 2 28777 case33lllrlrlrrll case33lllrlrlrrlr

theorem case33lllrlrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) 5 26988) :=
  EmptyBox.join 3 21196 case33lllrlrlrrl case33lllrlrlrrr

theorem case33lllrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) 2 25887) :=
  EmptyBox.join 5 26988 case33lllrlrlrl case33lllrlrlrr

theorem case33lllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 27842) :=
  EmptyBox.join 2 25887 case33lllrlrll case33lllrlrlr

theorem case33lllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 3 27842 case33lllrlrl case33lllrlrr

theorem case33lllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) :=
  EmptyBox.join 4 11023 case33lllrll case33lllrlr

theorem case33lllrrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23265) 29 92540) 5 26988) 2 24971) :=
  EmptyBox.join 4 6393 case33lllrrllllrl case33lllrrllllrr

theorem case33lllrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23265) 29 92540) 5 26988) :=
  EmptyBox.join 2 24971 case33lllrrlllll case33lllrrllllr

theorem case33lllrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23265) 29 92540) :=
  EmptyBox.join 5 26988 case33lllrrllll case33lllrrlllr

theorem case33lllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23265) :=
  EmptyBox.join 29 92540 case33lllrrlll case33lllrrllr

theorem case33lllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 3 23265 case33lllrrll case33lllrrlr

theorem case33lllrrrlllllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) 3 21357) 4 14375) 28 56943) 2 20870) :=
  EmptyBox.join 5 21961 case33lllrrrlllllrlrl case33lllrrrlllllrlrr

theorem case33lllrrrlllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) 3 21357) 4 14375) 28 56943) :=
  EmptyBox.join 2 20870 case33lllrrrlllllrll case33lllrrrlllllrlr

theorem case33lllrrrlllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) 3 21357) 4 14375) :=
  EmptyBox.join 28 56943 case33lllrrrlllllrl case33lllrrrlllllrr

theorem case33lllrrrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) 3 21357) :=
  EmptyBox.join 4 14375 case33lllrrrllllll case33lllrrrlllllr

theorem case33lllrrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) :=
  EmptyBox.join 3 21357 case33lllrrrlllll case33lllrrrllllr

theorem case33lllrrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) 5 25284) :=
  EmptyBox.join 4 14375 case33lllrrrlllrl case33lllrrrlllrr

theorem case33lllrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 29 80758) :=
  EmptyBox.join 5 25284 case33lllrrrllll case33lllrrrlllr

theorem case33lllrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) :=
  EmptyBox.join 29 80758 case33lllrrrlll case33lllrrrllr

theorem case33lllrrrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) 5 26988) 3 21441) 4 14375) :=
  EmptyBox.join 5 23290 case33lllrrrlrlllll case33lllrrrlrllllr

theorem case33lllrrrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) 5 26988) 3 21441) :=
  EmptyBox.join 4 14375 case33lllrrrlrllll case33lllrrrlrlllr

theorem case33lllrrrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) 5 26988) :=
  EmptyBox.join 3 21441 case33lllrrrlrlll case33lllrrrlrllr

theorem case33lllrrrlrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) 5 26988) 1 9484) :=
  EmptyBox.join 4 14375 case33lllrrrlrlrrl case33lllrrrlrlrrr

theorem case33lllrrrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) 5 26988) :=
  EmptyBox.join 1 9484 case33lllrrrlrlrl case33lllrrrlrlrr

theorem case33lllrrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) 2 27752) :=
  EmptyBox.join 5 26988 case33lllrrrlrll case33lllrrrlrlr

theorem case33lllrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) 2 24119) :=
  EmptyBox.join 2 27752 case33lllrrrlrl case33lllrrrlrr

theorem case33lllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) 3 23974) :=
  EmptyBox.join 2 24119 case33lllrrrll case33lllrrrlr

theorem case33lllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 3 23974 case33lllrrrl case33lllrrrr

theorem case33lllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 29 48790) :=
  EmptyBox.join 4 11023 case33lllrrl case33lllrrr

theorem case33lllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) :=
  EmptyBox.join 29 48790 case33lllrl case33lllrr

theorem case33lll : EmptyBox (config 16 33) (setHi (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) :=
  EmptyBox.join 5 19005 case33llll case33lllr

theorem case33llrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 4 11023) 29 75180) :=
  EmptyBox.join 5 26988 case33llrrrll case33llrrrlr

theorem case33llrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) 4 11023) :=
  EmptyBox.join 29 75180 case33llrrrl case33llrrrr

theorem case33llrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) 5 19005) :=
  EmptyBox.join 4 11023 case33llrrl case33llrrr

theorem case33llr : EmptyBox (config 16 33) (setLo (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) 20 9805) :=
  EmptyBox.join 5 19005 case33llrl case33llrr

theorem case33ll : EmptyBox (config 16 33) (setHi (setHi (seed (config 16 33)) 20 22639) 4 19005) :=
  EmptyBox.join 20 9805 case33lll case33llr

theorem case33lrlllrllrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) 2 20000) 28 71947) :=
  EmptyBox.join 4 21433 case33lrlllrllrllllll case33lrlllrllrlllllr

theorem case33lrlllrllrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) 2 20000) :=
  EmptyBox.join 28 71947 case33lrlllrllrlllll case33lrlllrllrllllr

theorem case33lrlllrllrlllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) 2 20000) 5 17937) 4 21433) :=
  EmptyBox.join 2 21415 case33lrlllrllrlllrrll case33lrlllrllrlllrrlr

theorem case33lrlllrllrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) 2 20000) 5 17937) :=
  EmptyBox.join 4 21433 case33lrlllrllrlllrrl case33lrlllrllrlllrrr

theorem case33lrlllrllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) 2 20000) :=
  EmptyBox.join 5 17937 case33lrlllrllrlllrl case33lrlllrllrlllrr

theorem case33lrlllrllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) 20 9599) :=
  EmptyBox.join 2 20000 case33lrlllrllrllll case33lrlllrllrlllr

theorem case33lrlllrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) 4 24785) :=
  EmptyBox.join 20 9599 case33lrlllrllrlll case33lrlllrllrllr

theorem case33lrlllrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) 3 19472) :=
  EmptyBox.join 4 24785 case33lrlllrllrll case33lrlllrllrlr

theorem case33lrlllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 5 15175) :=
  EmptyBox.join 3 19472 case33lrlllrllrl case33lrlllrllrr

theorem case33lrlllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) :=
  EmptyBox.join 5 15175 case33lrlllrlll case33lrlllrllr

theorem case33lrlllrlrlrllllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) 19 11024) 28 66381) 5 25462) :=
  EmptyBox.join 4 21433 case33lrlllrlrlrlllllllll case33lrlllrlrlrllllllllr

theorem case33lrlllrlrlrlllllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) 19 11024) 28 66381) 5 25462) 29 21360) :=
  EmptyBox.join 28 31444 case33lrlllrlrlrlllllllrrl case33lrlllrlrlrlllllllrrr

theorem case33lrlllrlrlrlllllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) 19 11024) 28 66381) 5 25462) :=
  EmptyBox.join 29 21360 case33lrlllrlrlrlllllllrl case33lrlllrlrlrlllllllrr

theorem case33lrlllrlrlrlllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) 19 11024) 28 66381) :=
  EmptyBox.join 5 25462 case33lrlllrlrlrllllllll case33lrlllrlrlrlllllllr

theorem case33lrlllrlrlrllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) 19 11024) :=
  EmptyBox.join 28 66381 case33lrlllrlrlrlllllll case33lrlllrlrlrllllllr

theorem case33lrlllrlrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 19716) :=
  EmptyBox.join 19 11024 case33lrlllrlrlrllllll case33lrlllrlrlrlllllr

theorem case33lrlllrlrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) :=
  EmptyBox.join 3 19716 case33lrlllrlrlrlllll case33lrlllrlrlrllllr

theorem case33lrlllrlrlrlllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) 2 21692) :=
  EmptyBox.join 5 26225 case33lrlllrlrlrlllrllrl case33lrlllrlrlrlllrllrr

theorem case33lrlllrlrlrlllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) :=
  EmptyBox.join 2 21692 case33lrlllrlrlrlllrlll case33lrlllrlrlrlllrllr

theorem case33lrlllrlrlrlllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) 2 21589) :=
  EmptyBox.join 5 25907 case33lrlllrlrlrlllrlrll case33lrlllrlrlrlllrlrlr

theorem case33lrlllrlrlrlllrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) 2 21589) 20 3976) 29 12347) :=
  EmptyBox.join 5 26261 case33lrlllrlrlrlllrlrrrrl case33lrlllrlrlrlllrlrrrrr

theorem case33lrlllrlrlrlllrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) 2 21589) 20 3976) :=
  EmptyBox.join 29 12347 case33lrlllrlrlrlllrlrrrl case33lrlllrlrlrlllrlrrrr

theorem case33lrlllrlrlrlllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) 2 21589) :=
  EmptyBox.join 20 3976 case33lrlllrlrlrlllrlrrl case33lrlllrlrlrlllrlrrr

theorem case33lrlllrlrlrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) 4 21433) :=
  EmptyBox.join 2 21589 case33lrlllrlrlrlllrlrl case33lrlllrlrlrlllrlrr

theorem case33lrlllrlrlrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) 3 18727) :=
  EmptyBox.join 4 21433 case33lrlllrlrlrlllrll case33lrlllrlrlrlllrlr

theorem case33lrlllrlrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) 2 20375) :=
  EmptyBox.join 3 18727 case33lrlllrlrlrlllrl case33lrlllrlrlrlllrr

theorem case33lrlllrlrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 12237) :=
  EmptyBox.join 2 20375 case33lrlllrlrlrllll case33lrlllrlrlrlllr

theorem case33lrlllrlrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) :=
  EmptyBox.join 20 12237 case33lrlllrlrlrlll case33lrlllrlrlrllr

theorem case33lrlllrlrlrlrlllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 3 18727) 28 55137) 19 12550) 1 9890) :=
  EmptyBox.join 20 6525 case33lrlllrlrlrlrlllllrl case33lrlllrlrlrlrlllllrr

theorem case33lrlllrlrlrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 3 18727) 28 55137) 19 12550) :=
  EmptyBox.join 1 9890 case33lrlllrlrlrlrllllll case33lrlllrlrlrlrlllllr

theorem case33lrlllrlrlrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 3 18727) 28 55137) :=
  EmptyBox.join 19 12550 case33lrlllrlrlrlrlllll case33lrlllrlrlrlrllllr

theorem case33lrlllrlrlrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 3 18727) :=
  EmptyBox.join 28 55137 case33lrlllrlrlrlrllll case33lrlllrlrlrlrlllr

theorem case33lrlllrlrlrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) :=
  EmptyBox.join 3 18727 case33lrlllrlrlrlrlll case33lrlllrlrlrlrllr

theorem case33lrlllrlrlrlrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) 19 14317) 28 57821) 3 19775) 29 21360) :=
  EmptyBox.join 29 29901 case33lrlllrlrlrlrlrllllrl case33lrlllrlrlrlrlrllllrr

theorem case33lrlllrlrlrlrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) 19 14317) 28 57821) 3 19775) :=
  EmptyBox.join 29 21360 case33lrlllrlrlrlrlrlllll case33lrlllrlrlrlrlrllllr

theorem case33lrlllrlrlrlrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) 19 14317) 28 57821) :=
  EmptyBox.join 3 19775 case33lrlllrlrlrlrlrllll case33lrlllrlrlrlrlrlllr

theorem case33lrlllrlrlrlrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) 19 14317) :=
  EmptyBox.join 28 57821 case33lrlllrlrlrlrlrlll case33lrlllrlrlrlrlrllr

theorem case33lrlllrlrlrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) :=
  EmptyBox.join 19 14317 case33lrlllrlrlrlrlrll case33lrlllrlrlrlrlrlr

theorem case33lrlllrlrlrlrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) 3 18727) :=
  EmptyBox.join 2 21605 case33lrlllrlrlrlrlrrll case33lrlllrlrlrlrlrrlr

theorem case33lrlllrlrlrlrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) 2 20375) :=
  EmptyBox.join 3 18727 case33lrlllrlrlrlrlrrl case33lrlllrlrlrlrlrrr

theorem case33lrlllrlrlrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) 4 22357) :=
  EmptyBox.join 2 20375 case33lrlllrlrlrlrlrl case33lrlllrlrlrlrlrr

theorem case33lrlllrlrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) 20 14829) :=
  EmptyBox.join 4 22357 case33lrlllrlrlrlrll case33lrlllrlrlrlrlr

theorem case33lrlllrlrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 5 28360) :=
  EmptyBox.join 20 14829 case33lrlllrlrlrlrl case33lrlllrlrlrlrr

theorem case33lrlllrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) :=
  EmptyBox.join 5 28360 case33lrlllrlrlrll case33lrlllrlrlrlr

theorem case33lrlllrlrlrrllllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 19 12726) 28 66096) 5 25458) :=
  EmptyBox.join 4 26193 case33lrlllrlrlrrllllllrl case33lrlllrlrlrrllllllrr

theorem case33lrlllrlrlrrllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 19 12726) 28 66096) :=
  EmptyBox.join 5 25458 case33lrlllrlrlrrlllllll case33lrlllrlrlrrllllllr

theorem case33lrlllrlrlrrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 19 12726) :=
  EmptyBox.join 28 66096 case33lrlllrlrlrrllllll case33lrlllrlrlrrlllllr

theorem case33lrlllrlrlrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) :=
  EmptyBox.join 19 12726 case33lrlllrlrlrrlllll case33lrlllrlrlrrllllr

theorem case33lrlllrlrlrrlllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 3 18781) 29 21360) 29 29901) :=
  EmptyBox.join 2 21274 case33lrlllrlrlrrlllrlrrl case33lrlllrlrlrrlllrlrrr

theorem case33lrlllrlrlrrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 3 18781) 29 21360) :=
  EmptyBox.join 29 29901 case33lrlllrlrlrrlllrlrl case33lrlllrlrlrrlllrlrr

theorem case33lrlllrlrlrrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) 3 18781) :=
  EmptyBox.join 29 21360 case33lrlllrlrlrrlllrll case33lrlllrlrlrrlllrlr

theorem case33lrlllrlrlrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 2 19833) :=
  EmptyBox.join 3 18781 case33lrlllrlrlrrlllrl case33lrlllrlrlrrlllrr

theorem case33lrlllrlrlrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) :=
  EmptyBox.join 2 19833 case33lrlllrlrlrrllll case33lrlllrlrlrrlllr

theorem case33lrlllrlrlrrllrlrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 2 20375) 1 9211) :=
  EmptyBox.join 20 4254 case33lrlllrlrlrrllrlrllrl case33lrlllrlrlrrllrlrllrr

theorem case33lrlllrlrlrrllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 2 20375) :=
  EmptyBox.join 1 9211 case33lrlllrlrlrrllrlrlll case33lrlllrlrlrrllrlrllr

theorem case33lrlllrlrlrrllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) :=
  EmptyBox.join 2 20375 case33lrlllrlrlrrllrlrll case33lrlllrlrlrrllrlrlr

theorem case33lrlllrlrlrrllrlrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) 3 17901) 19 14620) :=
  EmptyBox.join 5 30808 case33lrlllrlrlrrllrlrrrllll case33lrlllrlrlrrllrlrrrlllr

theorem case33lrlllrlrlrrllrlrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) 3 17901) :=
  EmptyBox.join 19 14620 case33lrlllrlrlrrllrlrrrlll case33lrlllrlrlrrllrlrrrllr

theorem case33lrlllrlrlrrllrlrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) :=
  EmptyBox.join 3 17901 case33lrlllrlrlrrllrlrrrll case33lrlllrlrlrrllrlrrrlr

theorem case33lrlllrlrlrrllrlrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) 3 17901) 2 21589) :=
  EmptyBox.join 5 30913 case33lrlllrlrlrrllrlrrrrlll case33lrlllrlrlrrllrlrrrrllr

theorem case33lrlllrlrlrrllrlrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) 3 17901) :=
  EmptyBox.join 2 21589 case33lrlllrlrlrrllrlrrrrll case33lrlllrlrlrrllrlrrrrlr

theorem case33lrlllrlrlrrllrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) 2 20375) :=
  EmptyBox.join 3 17901 case33lrlllrlrlrrllrlrrrrl case33lrlllrlrlrrllrlrrrrr

theorem case33lrlllrlrlrrllrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) 1 9211) :=
  EmptyBox.join 2 20375 case33lrlllrlrlrrllrlrrrl case33lrlllrlrlrrllrlrrrr

theorem case33lrlllrlrlrrllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) 20 6964) :=
  EmptyBox.join 1 9211 case33lrlllrlrlrrllrlrrl case33lrlllrlrlrrllrlrrr

theorem case33lrlllrlrlrrllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) 29 21360) :=
  EmptyBox.join 20 6964 case33lrlllrlrlrrllrlrl case33lrlllrlrlrrllrlrr

theorem case33lrlllrlrlrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) 3 19995) :=
  EmptyBox.join 29 21360 case33lrlllrlrlrrllrll case33lrlllrlrlrrllrlr

theorem case33lrlllrlrlrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) 5 28352) :=
  EmptyBox.join 3 19995 case33lrlllrlrlrrllrl case33lrlllrlrlrrllrr

theorem case33lrlllrlrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 20 15875) :=
  EmptyBox.join 5 28352 case33lrlllrlrlrrlll case33lrlllrlrlrrllr

theorem case33lrlllrlrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) :=
  EmptyBox.join 20 15875 case33lrlllrlrlrrll case33lrlllrlrlrrlr

theorem case33lrlllrlrlrrrrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) 5 28818) 19 10488) 4 30083) :=
  EmptyBox.join 2 18362 case33lrlllrlrlrrrrlllrlrl case33lrlllrlrlrrrrlllrlrr

theorem case33lrlllrlrlrrrrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) 5 28818) 19 10488) :=
  EmptyBox.join 4 30083 case33lrlllrlrlrrrrlllrll case33lrlllrlrlrrrrlllrlr

theorem case33lrlllrlrlrrrrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) 5 28818) :=
  EmptyBox.join 19 10488 case33lrlllrlrlrrrrlllrl case33lrlllrlrlrrrrlllrr

theorem case33lrlllrlrlrrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) :=
  EmptyBox.join 5 28818 case33lrlllrlrlrrrrllll case33lrlllrlrlrrrrlllr

theorem case33lrlllrlrlrrrrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) 3 18388) 20 14538) :=
  EmptyBox.join 2 21252 case33lrlllrlrlrrrrllrlll case33lrlllrlrlrrrrllrllr

theorem case33lrlllrlrlrrrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) 3 18388) :=
  EmptyBox.join 20 14538 case33lrlllrlrlrrrrllrll case33lrlllrlrlrrrrllrlr

theorem case33lrlllrlrlrrrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) 2 19794) :=
  EmptyBox.join 3 18388 case33lrlllrlrlrrrrllrl case33lrlllrlrlrrrrllrr

theorem case33lrlllrlrlrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 28 59056) :=
  EmptyBox.join 2 19794 case33lrlllrlrlrrrrlll case33lrlllrlrlrrrrllr

theorem case33lrlllrlrlrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) :=
  EmptyBox.join 28 59056 case33lrlllrlrlrrrrll case33lrlllrlrlrrrrlr

theorem case33lrlllrlrlrrrrrllllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) 20 13360) :=
  EmptyBox.join 19 6730 case33lrlllrlrlrrrrrllllrrlll case33lrlllrlrlrrrrrllllrrllr

theorem case33lrlllrlrlrrrrrllllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) :=
  EmptyBox.join 20 13360 case33lrlllrlrlrrrrrllllrrll case33lrlllrlrlrrrrrllllrrlr

theorem case33lrlllrlrlrrrrrllllrrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) 20 14808) 2 18221) 5 30517) :=
  EmptyBox.join 19 6730 case33lrlllrlrlrrrrrllllrrrllrl case33lrlllrlrlrrrrrllllrrrllrr

theorem case33lrlllrlrlrrrrrllllrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) 20 14808) 2 18221) :=
  EmptyBox.join 5 30517 case33lrlllrlrlrrrrrllllrrrlll case33lrlllrlrlrrrrrllllrrrllr

theorem case33lrlllrlrlrrrrrllllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) 20 14808) :=
  EmptyBox.join 2 18221 case33lrlllrlrlrrrrrllllrrrll case33lrlllrlrlrrrrrllllrrrlr

theorem case33lrlllrlrlrrrrrllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) 4 30083) :=
  EmptyBox.join 20 14808 case33lrlllrlrlrrrrrllllrrrl case33lrlllrlrlrrrrrllllrrrr

theorem case33lrlllrlrlrrrrrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) 1 9054) :=
  EmptyBox.join 4 30083 case33lrlllrlrlrrrrrllllrrl case33lrlllrlrlrrrrrllllrrr

theorem case33lrlllrlrlrrrrrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) 5 28818) :=
  EmptyBox.join 1 9054 case33lrlllrlrlrrrrrllllrl case33lrlllrlrlrrrrrllllrr

theorem case33lrlllrlrlrrrrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 19 14610) :=
  EmptyBox.join 5 28818 case33lrlllrlrlrrrrrlllll case33lrlllrlrlrrrrrllllr

theorem case33lrlllrlrlrrrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) :=
  EmptyBox.join 19 14610 case33lrlllrlrlrrrrrllll case33lrlllrlrlrrrrrlllr

theorem case33lrlllrlrlrrrrrllrllrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) 4 30083) 20 16058) 3 17738) 20 8034) 5 27947) :=
  EmptyBox.join 4 31211 case33lrlllrlrlrrrrrllrllrllrrl case33lrlllrlrlrrrrrllrllrllrrr

theorem case33lrlllrlrlrrrrrllrllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) 4 30083) 20 16058) 3 17738) 20 8034) :=
  EmptyBox.join 5 27947 case33lrlllrlrlrrrrrllrllrllrl case33lrlllrlrlrrrrrllrllrllrr

theorem case33lrlllrlrlrrrrrllrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) 4 30083) 20 16058) 3 17738) :=
  EmptyBox.join 20 8034 case33lrlllrlrlrrrrrllrllrlll case33lrlllrlrlrrrrrllrllrllr

theorem case33lrlllrlrlrrrrrllrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) 4 30083) 20 16058) :=
  EmptyBox.join 3 17738 case33lrlllrlrlrrrrrllrllrll case33lrlllrlrlrrrrrllrllrlr

theorem case33lrlllrlrlrrrrrllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) 4 30083) :=
  EmptyBox.join 20 16058 case33lrlllrlrlrrrrrllrllrl case33lrlllrlrlrrrrrllrllrr

theorem case33lrlllrlrlrrrrrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) 3 18493) :=
  EmptyBox.join 4 30083 case33lrlllrlrlrrrrrllrlll case33lrlllrlrlrrrrrllrllr

theorem case33lrlllrlrlrrrrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) 2 21111) :=
  EmptyBox.join 3 18493 case33lrlllrlrlrrrrrllrll case33lrlllrlrlrrrrrllrlr

theorem case33lrlllrlrlrrrrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) 2 19552) :=
  EmptyBox.join 2 21111 case33lrlllrlrlrrrrrllrl case33lrlllrlrlrrrrrllrr

theorem case33lrlllrlrlrrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 28 56837) :=
  EmptyBox.join 2 19552 case33lrlllrlrlrrrrrlll case33lrlllrlrlrrrrrllr

theorem case33lrlllrlrlrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) :=
  EmptyBox.join 28 56837 case33lrlllrlrlrrrrrll case33lrlllrlrlrrrrrlr

theorem case33lrlllrlrlrrrrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 20 14965) 28 54872) :=
  EmptyBox.join 2 19421 case33lrlllrlrlrrrrrrllll case33lrlllrlrlrrrrrrlllr

theorem case33lrlllrlrlrrrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 20 14965) :=
  EmptyBox.join 28 54872 case33lrlllrlrlrrrrrrlll case33lrlllrlrlrrrrrrllr

theorem case33lrlllrlrlrrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) :=
  EmptyBox.join 20 14965 case33lrlllrlrlrrrrrrll case33lrlllrlrlrrrrrrlr

theorem case33lrlllrlrlrrrrrrrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) 20 14390) 3 18639) 19 15009) 20 6341) 19 6039) :=
  EmptyBox.join 5 30904 case33lrlllrlrlrrrrrrrlrllllrrl case33lrlllrlrlrrrrrrrlrllllrrr

theorem case33lrlllrlrlrrrrrrrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) 20 14390) 3 18639) 19 15009) 20 6341) :=
  EmptyBox.join 19 6039 case33lrlllrlrlrrrrrrrlrllllrl case33lrlllrlrlrrrrrrrlrllllrr

theorem case33lrlllrlrlrrrrrrrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) 20 14390) 3 18639) 19 15009) :=
  EmptyBox.join 20 6341 case33lrlllrlrlrrrrrrrlrlllll case33lrlllrlrlrrrrrrrlrllllr

theorem case33lrlllrlrlrrrrrrrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) 20 14390) 3 18639) :=
  EmptyBox.join 19 15009 case33lrlllrlrlrrrrrrrlrllll case33lrlllrlrlrrrrrrrlrlllr

theorem case33lrlllrlrlrrrrrrrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) 20 14390) :=
  EmptyBox.join 3 18639 case33lrlllrlrlrrrrrrrlrlll case33lrlllrlrlrrrrrrrlrllr

theorem case33lrlllrlrlrrrrrrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) 2 20009) :=
  EmptyBox.join 20 14390 case33lrlllrlrlrrrrrrrlrll case33lrlllrlrlrrrrrrrlrlr

theorem case33lrlllrlrlrrrrrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 1 9257) :=
  EmptyBox.join 2 20009 case33lrlllrlrlrrrrrrrlrl case33lrlllrlrlrrrrrrrlrr

theorem case33lrlllrlrlrrrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) :=
  EmptyBox.join 1 9257 case33lrlllrlrlrrrrrrrll case33lrlllrlrlrrrrrrrlr

theorem case33lrlllrlrlrrrrrrrrllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) 2 21102) 1 8982) 2 19120) 19 11371) 28 49749) :=
  EmptyBox.join 2 17971 case33lrlllrlrlrrrrrrrrllrllll case33lrlllrlrlrrrrrrrrllrlllr

theorem case33lrlllrlrlrrrrrrrrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) 2 21102) 1 8982) 2 19120) 19 11371) :=
  EmptyBox.join 28 49749 case33lrlllrlrlrrrrrrrrllrlll case33lrlllrlrlrrrrrrrrllrllr

theorem case33lrlllrlrlrrrrrrrrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) 2 21102) 1 8982) 2 19120) :=
  EmptyBox.join 19 11371 case33lrlllrlrlrrrrrrrrllrll case33lrlllrlrlrrrrrrrrllrlr

theorem case33lrlllrlrlrrrrrrrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) 2 21102) 1 8982) :=
  EmptyBox.join 2 19120 case33lrlllrlrlrrrrrrrrllrl case33lrlllrlrlrrrrrrrrllrr

theorem case33lrlllrlrlrrrrrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) 2 21102) :=
  EmptyBox.join 1 8982 case33lrlllrlrlrrrrrrrrlll case33lrlllrlrlrrrrrrrrllr

theorem case33lrlllrlrlrrrrrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) 20 10323) :=
  EmptyBox.join 2 21102 case33lrlllrlrlrrrrrrrrll case33lrlllrlrlrrrrrrrrlr

theorem case33lrlllrlrlrrrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) 4 30083) :=
  EmptyBox.join 20 10323 case33lrlllrlrlrrrrrrrrl case33lrlllrlrlrrrrrrrrr

theorem case33lrlllrlrlrrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) 5 28818) :=
  EmptyBox.join 4 30083 case33lrlllrlrlrrrrrrrl case33lrlllrlrlrrrrrrrr

theorem case33lrlllrlrlrrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) 29 31222) :=
  EmptyBox.join 5 28818 case33lrlllrlrlrrrrrrl case33lrlllrlrlrrrrrrr

theorem case33lrlllrlrlrrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) 29 27700) :=
  EmptyBox.join 29 31222 case33lrlllrlrlrrrrrl case33lrlllrlrlrrrrrr

theorem case33lrlllrlrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) 29 21360) :=
  EmptyBox.join 29 27700 case33lrlllrlrlrrrrl case33lrlllrlrlrrrrr

theorem case33lrlllrlrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) 4 28138) :=
  EmptyBox.join 29 21360 case33lrlllrlrlrrrl case33lrlllrlrlrrrr

theorem case33lrlllrlrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) 4 24785) :=
  EmptyBox.join 4 28138 case33lrlllrlrlrrl case33lrlllrlrlrrr

theorem case33lrlllrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) 1 5718) :=
  EmptyBox.join 4 24785 case33lrlllrlrlrl case33lrlllrlrlrr

theorem case33lrlllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) 3 21963) :=
  EmptyBox.join 1 5718 case33lrlllrlrll case33lrlllrlrlr

theorem case33lrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) 5 23363) :=
  EmptyBox.join 3 21963 case33lrlllrlrl case33lrlllrlrr

theorem case33lrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) 11 21706) :=
  EmptyBox.join 5 23363 case33lrlllrll case33lrlllrlr

theorem case33lrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 10376) :=
  EmptyBox.join 11 21706 case33lrlllrl case33lrlllrr

theorem case33lrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) :=
  EmptyBox.join 5 10376 case33lrllll case33lrlllr

theorem case33lrllrrllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 20 6953) 3 18898) 28 75843) 4 24785) :=
  EmptyBox.join 2 20309 case33lrllrrlllllll case33lrllrrllllllr

theorem case33lrllrrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 20 6953) 3 18898) 28 75843) :=
  EmptyBox.join 4 24785 case33lrllrrllllll case33lrllrrlllllr

theorem case33lrllrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 20 6953) 3 18898) :=
  EmptyBox.join 28 75843 case33lrllrrlllll case33lrllrrllllr

theorem case33lrllrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 20 6953) :=
  EmptyBox.join 3 18898 case33lrllrrllll case33lrllrrlllr

theorem case33lrllrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) :=
  EmptyBox.join 20 6953 case33lrllrrlll case33lrllrrllr

theorem case33lrllrrlrllllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 20 11294) 1 6157) :=
  EmptyBox.join 20 5040 case33lrllrrlrllllllrl case33lrllrrlrllllllrr

theorem case33lrllrrlrllllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 20 11294) :=
  EmptyBox.join 1 6157 case33lrllrrlrlllllll case33lrllrrlrllllllr

theorem case33lrllrrlrlllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) :=
  EmptyBox.join 20 11294 case33lrllrrlrllllll case33lrllrrlrlllllr

theorem case33lrllrrlrllllrllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 3 20400) 1 6157) 2 22030) 4 21433) :=
  EmptyBox.join 5 25024 case33lrllrrlrllllrllrlrl case33lrllrrlrllllrllrlrr

theorem case33lrllrrlrllllrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 3 20400) 1 6157) 2 22030) :=
  EmptyBox.join 4 21433 case33lrllrrlrllllrllrll case33lrllrrlrllllrllrlr

theorem case33lrllrrlrllllrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 3 20400) 1 6157) 2 22030) :=
  EmptyBox.join 4 21433 case33lrllrrlrllllrllrrl case33lrllrrlrllllrllrrr

theorem case33lrllrrlrllllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 3 20400) 1 6157) :=
  EmptyBox.join 2 22030 case33lrllrrlrllllrllrl case33lrllrrlrllllrllrr

theorem case33lrllrrlrllllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 3 20400) :=
  EmptyBox.join 1 6157 case33lrllrrlrllllrlll case33lrllrrlrllllrllr

theorem case33lrllrrlrllllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) :=
  EmptyBox.join 3 20400 case33lrllrrlrllllrll case33lrllrrlrllllrlr

theorem case33lrllrrlrllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) 1 6157) :=
  EmptyBox.join 4 21433 case33lrllrrlrllllrrrl case33lrllrrlrllllrrrr

theorem case33lrllrrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) 29 42544) :=
  EmptyBox.join 1 6157 case33lrllrrlrllllrrl case33lrllrrlrllllrrr

theorem case33lrllrrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 2 20375) :=
  EmptyBox.join 29 42544 case33lrllrrlrllllrl case33lrllrrlrllllrr

theorem case33lrllrrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) :=
  EmptyBox.join 2 20375 case33lrllrrlrlllll case33lrllrrlrllllr

theorem case33lrllrrlrlllrlrlllrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) 19 15284) 5 29822) 28 45932) 3 18061) 2 18699) :=
  EmptyBox.join 2 19671 case33lrllrrlrlllrlrlllrllrl case33lrllrrlrlllrlrlllrllrr

theorem case33lrllrrlrlllrlrlllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) 19 15284) 5 29822) 28 45932) 3 18061) :=
  EmptyBox.join 2 18699 case33lrllrrlrlllrlrlllrlll case33lrllrrlrlllrlrlllrllr

theorem case33lrllrrlrlllrlrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) 19 15284) 5 29822) 28 45932) :=
  EmptyBox.join 3 18061 case33lrllrrlrlllrlrlllrll case33lrllrrlrlllrlrlllrlr

theorem case33lrllrrlrlllrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) 19 15284) 5 29822) :=
  EmptyBox.join 28 45932 case33lrllrrlrlllrlrlllrl case33lrllrrlrlllrlrlllrr

theorem case33lrllrrlrlllrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) 19 15284) :=
  EmptyBox.join 5 29822 case33lrllrrlrlllrlrllll case33lrllrrlrlllrlrlllr

theorem case33lrllrrlrlllrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 20377) :=
  EmptyBox.join 19 15284 case33lrllrrlrlllrlrlll case33lrllrrlrlllrlrllr

theorem case33lrllrrlrlllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) :=
  EmptyBox.join 3 20377 case33lrllrrlrlllrlrll case33lrllrrlrlllrlrlr

theorem case33lrllrrlrlllrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 18907) 2 22017) :=
  EmptyBox.join 5 29822 case33lrllrrlrlllrlrrlll case33lrllrrlrlllrlrrllr

theorem case33lrllrrlrlllrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 18907) 2 22017) :=
  EmptyBox.join 4 21433 case33lrllrrlrlllrlrrlrl case33lrllrrlrlllrlrrlrr

theorem case33lrllrrlrlllrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 18907) :=
  EmptyBox.join 2 22017 case33lrllrrlrlllrlrrll case33lrllrrlrlllrlrrlr

theorem case33lrllrrlrlllrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) :=
  EmptyBox.join 3 18907 case33lrllrrlrlllrlrrl case33lrllrrlrlllrlrrr

theorem case33lrllrrlrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) :=
  EmptyBox.join 2 20375 case33lrllrrlrlllrlrl case33lrllrrlrlllrlrr

theorem case33lrllrrlrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) :=
  EmptyBox.join 1 9206 case33lrllrrlrlllrll case33lrllrrlrlllrlr

theorem case33lrllrrlrlllrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) 3 18907) :=
  EmptyBox.join 4 21433 case33lrllrrlrlllrrrrll case33lrllrrlrlllrrrrlr

theorem case33lrllrrlrlllrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) 2 20375) :=
  EmptyBox.join 3 18907 case33lrllrrlrlllrrrrl case33lrllrrlrlllrrrrr

theorem case33lrllrrlrlllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) 1 9206) :=
  EmptyBox.join 2 20375 case33lrllrrlrlllrrrl case33lrllrrlrlllrrrr

theorem case33lrllrrlrlllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) 29 42544) :=
  EmptyBox.join 1 9206 case33lrllrrlrlllrrl case33lrllrrlrlllrrr

theorem case33lrllrrlrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) 5 27688) :=
  EmptyBox.join 29 42544 case33lrllrrlrlllrl case33lrllrrlrlllrr

theorem case33lrllrrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) 29 51461) :=
  EmptyBox.join 5 27688 case33lrllrrlrllll case33lrllrrlrlllr

theorem case33lrllrrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 3 22392) :=
  EmptyBox.join 29 51461 case33lrllrrlrlll case33lrllrrlrllr

theorem case33lrllrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) :=
  EmptyBox.join 3 22392 case33lrllrrlrll case33lrllrrlrlr

theorem case33lrllrrlrrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 5 27889) 1 8483) :=
  EmptyBox.join 1 11801 case33lrllrrlrrllrrl case33lrllrrlrrllrrr

theorem case33lrllrrlrrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 5 27889) :=
  EmptyBox.join 1 8483 case33lrllrrlrrllrl case33lrllrrlrrllrr

theorem case33lrllrrlrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) :=
  EmptyBox.join 5 27889 case33lrllrrlrrlll case33lrllrrlrrllr

theorem case33lrllrrlrrlrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) 29 43369) 1 5535) 5 28705) :=
  EmptyBox.join 4 28138 case33lrllrrlrrlrllrll case33lrllrrlrrlrllrlr

theorem case33lrllrrlrrlrllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) 29 43369) 1 5535) 5 28705) 1 8962) :=
  EmptyBox.join 4 28138 case33lrllrrlrrlrllrrrl case33lrllrrlrrlrllrrrr

theorem case33lrllrrlrrlrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) 29 43369) 1 5535) 5 28705) :=
  EmptyBox.join 1 8962 case33lrllrrlrrlrllrrl case33lrllrrlrrlrllrrr

theorem case33lrllrrlrrlrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) 29 43369) 1 5535) :=
  EmptyBox.join 5 28705 case33lrllrrlrrlrllrl case33lrllrrlrrlrllrr

theorem case33lrllrrlrrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) 29 43369) :=
  EmptyBox.join 1 5535 case33lrllrrlrrlrlll case33lrllrrlrrlrllr

theorem case33lrllrrlrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) 3 20326) :=
  EmptyBox.join 29 43369 case33lrllrrlrrlrll case33lrllrrlrrlrlr

theorem case33lrllrrlrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) 2 19900) :=
  EmptyBox.join 3 20326 case33lrllrrlrrlrl case33lrllrrlrrlrr

theorem case33lrllrrlrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) 29 51461) :=
  EmptyBox.join 2 19900 case33lrllrrlrrll case33lrllrrlrrlr

theorem case33lrllrrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) 4 24785) :=
  EmptyBox.join 29 51461 case33lrllrrlrrl case33lrllrrlrrr

theorem case33lrllrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) 5 23095) :=
  EmptyBox.join 4 24785 case33lrllrrlrl case33lrllrrlrr

theorem case33lrllrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) 20 15847) :=
  EmptyBox.join 5 23095 case33lrllrrll case33lrllrrlr

theorem case33lrllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) 5 9738) :=
  EmptyBox.join 20 15847 case33lrllrrl case33lrllrrr

theorem case33lrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 29 36086) :=
  EmptyBox.join 5 9738 case33lrllrl case33lrllrr

theorem case33lrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) :=
  EmptyBox.join 29 36086 case33lrlll case33lrllr

theorem case33lrlrlrllllrrrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) 5 26448) 3 21804) 29 19787) 3 18660) 1 8354) :=
  EmptyBox.join 2 25037 case33lrlrlrllllrrrlrlrl case33lrlrlrllllrrrlrlrr

theorem case33lrlrlrllllrrrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) 5 26448) 3 21804) 29 19787) 3 18660) :=
  EmptyBox.join 1 8354 case33lrlrlrllllrrrlrll case33lrlrlrllllrrrlrlr

theorem case33lrlrlrllllrrrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) 5 26448) 3 21804) 29 19787) :=
  EmptyBox.join 3 18660 case33lrlrlrllllrrrlrl case33lrlrlrllllrrrlrr

theorem case33lrlrlrllllrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) 5 26448) 3 21804) :=
  EmptyBox.join 29 19787 case33lrlrlrllllrrrll case33lrlrlrllllrrrlr

theorem case33lrlrlrllllrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) 5 26448) :=
  EmptyBox.join 3 21804 case33lrlrlrllllrrrl case33lrlrlrllllrrrr

theorem case33lrlrlrllllrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) 29 13624) :=
  EmptyBox.join 5 26448 case33lrlrlrllllrrl case33lrlrlrllllrrr

theorem case33lrlrlrllllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) 5 17720) :=
  EmptyBox.join 29 13624 case33lrlrlrllllrl case33lrlrlrllllrr

theorem case33lrlrlrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25720) :=
  EmptyBox.join 5 17720 case33lrlrlrlllll case33lrlrlrllllr

theorem case33lrlrlrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) :=
  EmptyBox.join 4 25720 case33lrlrlrllll case33lrlrlrlllr

theorem case33lrlrlrllrlllrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) 29 60825) 20 3818) 29 44898) 1 6184) 3 18508) :=
  EmptyBox.join 4 21569 case33lrlrlrllrlllrlrlrll case33lrlrlrllrlllrlrlrlr

theorem case33lrlrlrllrlllrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) 29 60825) 20 3818) 29 44898) 1 6184) :=
  EmptyBox.join 3 18508 case33lrlrlrllrlllrlrlrl case33lrlrlrllrlllrlrlrr

theorem case33lrlrlrllrlllrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) 29 60825) 20 3818) 29 44898) :=
  EmptyBox.join 1 6184 case33lrlrlrllrlllrlrll case33lrlrlrllrlllrlrlr

theorem case33lrlrlrllrlllrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) 29 60825) 20 3818) :=
  EmptyBox.join 29 44898 case33lrlrlrllrlllrlrl case33lrlrlrllrlllrlrr

theorem case33lrlrlrllrlllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) 29 60825) :=
  EmptyBox.join 20 3818 case33lrlrlrllrlllrll case33lrlrlrllrlllrlr

theorem case33lrlrlrllrlllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) 5 23169) :=
  EmptyBox.join 29 60825 case33lrlrlrllrlllrl case33lrlrlrllrlllrr

theorem case33lrlrlrllrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) 3 21442) :=
  EmptyBox.join 5 23169 case33lrlrlrllrllll case33lrlrlrllrlllr

theorem case33lrlrlrllrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) 11 20772) :=
  EmptyBox.join 3 21442 case33lrlrlrllrlll case33lrlrlrllrllr

theorem case33lrlrlrllrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) 4 25110) :=
  EmptyBox.join 11 20772 case33lrlrlrllrll case33lrlrlrllrlr

theorem case33lrlrlrllr : EmptyBox (config 16 33) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) 29 33365) :=
  EmptyBox.join 4 25110 case33lrlrlrllrl case33lrlrlrllrr

theorem case33lrlrlrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) 3 24276) :=
  EmptyBox.join 29 33365 case33lrlrlrlll case33lrlrlrllr

theorem case33lrlrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) 2 27221) :=
  EmptyBox.join 3 24276 case33lrlrlrll case33lrlrlrlr

theorem case33lrlrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 9913) :=
  EmptyBox.join 2 27221 case33lrlrlrl case33lrlrlrr

theorem case33lrlrl : EmptyBox (config 16 33) (setHi (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) :=
  EmptyBox.join 5 9913 case33lrlrll case33lrlrlr

theorem case33lrlrrrrllll : EmptyBox (config 16 33) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) 5 24921) 3 24908) 4 25277) 2 27256) 3 19964) :=
  EmptyBox.join 3 18184 case33lrlrrrrlllll case33lrlrrrrllllr

theorem case33lrlrrrrlll : EmptyBox (config 16 33) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) 5 24921) 3 24908) 4 25277) 2 27256) :=
  EmptyBox.join 3 19964 case33lrlrrrrllll case33lrlrrrrlllr

theorem case33lrlrrrrll : EmptyBox (config 16 33) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) 5 24921) 3 24908) 4 25277) :=
  EmptyBox.join 2 27256 case33lrlrrrrlll case33lrlrrrrllr

theorem case33lrlrrrrl : EmptyBox (config 16 33) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) 5 24921) 3 24908) :=
  EmptyBox.join 4 25277 case33lrlrrrrll case33lrlrrrrlr

theorem case33lrlrrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) 5 24921) :=
  EmptyBox.join 3 24908 case33lrlrrrrl case33lrlrrrrr

theorem case33lrlrrr : EmptyBox (config 16 33) (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) 5 14084) :=
  EmptyBox.join 5 24921 case33lrlrrrl case33lrlrrrr

theorem case33lrlrr : EmptyBox (config 16 33) (setLo (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) 20 9805) :=
  EmptyBox.join 5 14084 case33lrlrrl case33lrlrrr

theorem case33lrlr : EmptyBox (config 16 33) (setLo (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) 2 23265) :=
  EmptyBox.join 20 9805 case33lrlrl case33lrlrr

theorem case33lrl : EmptyBox (config 16 33) (setHi (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) 29 72693) :=
  EmptyBox.join 2 23265 case33lrll case33lrlr

theorem case33lr : EmptyBox (config 16 33) (setLo (setHi (seed (config 16 33)) 20 22639) 4 19005) :=
  EmptyBox.join 29 72693 case33lrl case33lrr

theorem case33l : EmptyBox (config 16 33) (setHi (seed (config 16 33)) 20 22639) :=
  EmptyBox.join 4 19005 case33ll case33lr

theorem case33 : EmptyBox (config 16 33) (seed (config 16 33)) :=
  EmptyBox.join 20 22639 case33l case33r

theorem done33 : rejects (config 16 33) := EmptyBox.done case33

theorem case41llllllrlrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) 29 78364) 5 5798) 28 91327) 2 20730) 3 13065) :=
  EmptyBox.join 4 6393 case41llllllrlrlrrl case41llllllrlrlrrr

theorem case41llllllrlrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) 29 78364) 5 5798) 28 91327) 2 20730) :=
  EmptyBox.join 3 13065 case41llllllrlrlrl case41llllllrlrlrr

theorem case41llllllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) 29 78364) 5 5798) 28 91327) :=
  EmptyBox.join 2 20730 case41llllllrlrll case41llllllrlrlr

theorem case41llllllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) 29 78364) 5 5798) :=
  EmptyBox.join 28 91327 case41llllllrlrl case41llllllrlrr

theorem case41llllllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) 29 78364) :=
  EmptyBox.join 5 5798 case41llllllrll case41llllllrlr

theorem case41llllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) 3 9404) :=
  EmptyBox.join 29 78364 case41llllllrl case41llllllrr

theorem case41llllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 5696) :=
  EmptyBox.join 3 9404 case41lllllll case41llllllr

theorem case41lllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) :=
  EmptyBox.join 20 5696 case41llllll case41lllllr

theorem case41llllrlrrllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) 29 48790) 28 77559) 5 13780) 20 5235) 2 20779) :=
  EmptyBox.join 1 9503 case41llllrlrrllllrl case41llllrlrrllllrr

theorem case41llllrlrrllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) 29 48790) 28 77559) 5 13780) 20 5235) :=
  EmptyBox.join 2 20779 case41llllrlrrlllll case41llllrlrrllllr

theorem case41llllrlrrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) 29 48790) 28 77559) 5 13780) :=
  EmptyBox.join 20 5235 case41llllrlrrllll case41llllrlrrlllr

theorem case41llllrlrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) 29 48790) 28 77559) :=
  EmptyBox.join 5 13780 case41llllrlrrlll case41llllrlrrllr

theorem case41llllrlrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) 29 48790) :=
  EmptyBox.join 28 77559 case41llllrlrrll case41llllrlrrlr

theorem case41llllrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) 3 9829) :=
  EmptyBox.join 29 48790 case41llllrlrrl case41llllrlrrr

theorem case41llllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) 4 4695) :=
  EmptyBox.join 3 9829 case41llllrlrl case41llllrlrr

theorem case41llllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) 20 8256) :=
  EmptyBox.join 4 4695 case41llllrll case41llllrlr

theorem case41llllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 5 9997) :=
  EmptyBox.join 20 8256 case41llllrl case41llllrr

theorem case41llll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) :=
  EmptyBox.join 5 9997 case41lllll case41llllr

theorem case41lllrlllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) :=
  EmptyBox.join 5 6393 case41lllrlllrll case41lllrlllrlr

theorem case41lllrlllrrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) 5 6393) 2 27660) :=
  EmptyBox.join 4 8706 case41lllrlllrrlrll case41lllrlllrrlrlr

theorem case41lllrlllrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) 5 6393) :=
  EmptyBox.join 2 27660 case41lllrlllrrlrl case41lllrlllrrlrr

theorem case41lllrlllrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) :=
  EmptyBox.join 5 6393 case41lllrlllrrll case41lllrlllrrlr

theorem case41lllrlllrrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) 29 77483) 5 6393) :=
  EmptyBox.join 2 27660 case41lllrlllrrrlrl case41lllrlllrrrlrr

theorem case41lllrlllrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) 29 77483) :=
  EmptyBox.join 5 6393 case41lllrlllrrrll case41lllrlllrrrlr

theorem case41lllrlllrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) 29 51781) :=
  EmptyBox.join 29 77483 case41lllrlllrrrl case41lllrlllrrrr

theorem case41lllrlllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) 4 6393) :=
  EmptyBox.join 29 51781 case41lllrlllrrl case41lllrlllrrr

theorem case41lllrlllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) 3 9503) :=
  EmptyBox.join 4 6393 case41lllrlllrl case41lllrlllrr

theorem case41lllrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 6071) :=
  EmptyBox.join 3 9503 case41lllrllll case41lllrlllr

theorem case41lllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) :=
  EmptyBox.join 20 6071 case41lllrlll case41lllrllr

theorem case41lllrlrlrlllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 28 51176) 5 15653) 3 11034) 2 27660) 4 6549) :=
  EmptyBox.join 5 13512 case41lllrlrlrlllrlrl case41lllrlrlrlllrlrr

theorem case41lllrlrlrlllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 28 51176) 5 15653) 3 11034) 2 27660) :=
  EmptyBox.join 4 6549 case41lllrlrlrlllrll case41lllrlrlrlllrlr

theorem case41lllrlrlrlllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 28 51176) 5 15653) 3 11034) :=
  EmptyBox.join 2 27660 case41lllrlrlrlllrl case41lllrlrlrlllrr

theorem case41lllrlrlrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 28 51176) 5 15653) :=
  EmptyBox.join 3 11034 case41lllrlrlrllll case41lllrlrlrlllr

theorem case41lllrlrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 28 51176) :=
  EmptyBox.join 5 15653 case41lllrlrlrlll case41lllrlrlrllr

theorem case41lllrlrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) :=
  EmptyBox.join 28 51176 case41lllrlrlrll case41lllrlrlrlr

theorem case41lllrlrlrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 3 10999) 29 90787) :=
  EmptyBox.join 2 27660 case41lllrlrlrrrll case41lllrlrlrrrlr

theorem case41lllrlrlrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) 3 10999) :=
  EmptyBox.join 29 90787 case41lllrlrlrrrl case41lllrlrlrrrr

theorem case41lllrlrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) 29 48790) :=
  EmptyBox.join 3 10999 case41lllrlrlrrl case41lllrlrlrrr

theorem case41lllrlrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) 4 4601) :=
  EmptyBox.join 29 48790 case41lllrlrlrl case41lllrlrlrr

theorem case41lllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) 20 8504) :=
  EmptyBox.join 4 4601 case41lllrlrll case41lllrlrlr

theorem case41lllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) 5 11023) :=
  EmptyBox.join 20 8504 case41lllrlrl case41lllrlrr

theorem case41lllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) 28 75020) :=
  EmptyBox.join 5 11023 case41lllrll case41lllrlr

theorem case41lllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 2 23961) :=
  EmptyBox.join 28 75020 case41lllrl case41lllrr

theorem case41lll : EmptyBox (config 16 41) (setHi (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) :=
  EmptyBox.join 2 23961 case41llll case41lllr

theorem case41llrllllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 29 71833) 28 58641) 1 9505) :=
  EmptyBox.join 20 3792 case41llrlllllll case41llrllllllr

theorem case41llrlllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 29 71833) 28 58641) :=
  EmptyBox.join 1 9505 case41llrllllll case41llrlllllr

theorem case41llrllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 29 71833) :=
  EmptyBox.join 28 58641 case41llrlllll case41llrllllr

theorem case41llrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) :=
  EmptyBox.join 29 71833 case41llrllll case41llrlllr

theorem case41llrllrlllllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) 28 93237) 5 3844) 20 1671) :=
  EmptyBox.join 4 14615 case41llrllrlllllrrl case41llrllrlllllrrr

theorem case41llrllrlllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) 28 93237) 5 3844) :=
  EmptyBox.join 20 1671 case41llrllrlllllrl case41llrllrlllllrr

theorem case41llrllrlllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) 28 93237) :=
  EmptyBox.join 5 3844 case41llrllrllllll case41llrllrlllllr

theorem case41llrllrllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) :=
  EmptyBox.join 28 93237 case41llrllrlllll case41llrllrllllr

theorem case41llrllrlllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) 28 92494) :=
  EmptyBox.join 3 12393 case41llrllrlllrll case41llrllrlllrlr

theorem case41llrllrlllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 29 37940) :=
  EmptyBox.join 28 92494 case41llrllrlllrl case41llrllrlllrr

theorem case41llrllrlll : EmptyBox (config 16 41) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) :=
  EmptyBox.join 29 37940 case41llrllrllll case41llrllrlllr

theorem case41llrllrllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 4 15512) 5 6393) 28 86354) :=
  EmptyBox.join 3 12393 case41llrllrllrlrll case41llrllrllrlrlr

theorem case41llrllrllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 4 15512) 5 6393) :=
  EmptyBox.join 28 86354 case41llrllrllrlrl case41llrllrllrlrr

theorem case41llrllrllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 4 15512) :=
  EmptyBox.join 5 6393 case41llrllrllrll case41llrllrllrlr

theorem case41llrllrllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) 4 15512) :=
  EmptyBox.join 5 3358 case41llrllrllrrl case41llrllrllrrr

theorem case41llrllrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) 20 3792) :=
  EmptyBox.join 4 15512 case41llrllrllrl case41llrllrllrr

theorem case41llrllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) 29 78146) :=
  EmptyBox.join 20 3792 case41llrllrlll case41llrllrllr

theorem case41llrllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) :=
  EmptyBox.join 29 78146 case41llrllrll case41llrllrlr

theorem case41llrllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) 2 23265) :=
  EmptyBox.join 29 48790 case41llrllrrl case41llrllrrr

theorem case41llrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) 3 9503) :=
  EmptyBox.join 2 23265 case41llrllrl case41llrllrr

theorem case41llrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 8321) :=
  EmptyBox.join 3 9503 case41llrlll case41llrllr

theorem case41llrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) :=
  EmptyBox.join 20 8321 case41llrll case41llrlr

theorem case41llrrlrlllllrllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 5737) 5 12795) 29 28728) :=
  EmptyBox.join 5 13823 case41llrrlrlllllrllrrl case41llrrlrlllllrllrrr

theorem case41llrrlrlllllrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 5737) 5 12795) :=
  EmptyBox.join 29 28728 case41llrrlrlllllrllrl case41llrrlrlllllrllrr

theorem case41llrrlrlllllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 5737) :=
  EmptyBox.join 5 12795 case41llrrlrlllllrlll case41llrrlrlllllrllr

theorem case41llrrlrlllllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) :=
  EmptyBox.join 20 5737 case41llrrlrlllllrll case41llrrlrlllllrlr

theorem case41llrrlrlllllrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) :=
  EmptyBox.join 4 12816 case41llrrlrlllllrrlll case41llrrlrlllllrrllr

theorem case41llrrlrlllllrrlrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) 19 8380) 3 14218) :=
  EmptyBox.join 4 13289 case41llrrlrlllllrrlrllrl case41llrrlrlllllrrlrllrr

theorem case41llrrlrlllllrrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) 19 8380) :=
  EmptyBox.join 3 14218 case41llrrlrlllllrrlrlll case41llrrlrlllllrrlrllr

theorem case41llrrlrlllllrrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) :=
  EmptyBox.join 19 8380 case41llrrlrlllllrrlrll case41llrrlrlllllrrlrlr

theorem case41llrrlrlllllrrlrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) 19 8688) 28 56117) :=
  EmptyBox.join 4 13372 case41llrrlrlllllrrlrrlll case41llrrlrlllllrrlrrllr

theorem case41llrrlrlllllrrlrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) 19 8688) :=
  EmptyBox.join 28 56117 case41llrrlrlllllrrlrrll case41llrrlrlllllrrlrrlr

theorem case41llrrlrlllllrrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) 2 21869) :=
  EmptyBox.join 19 8688 case41llrrlrlllllrrlrrl case41llrrlrlllllrrlrrr

theorem case41llrrlrlllllrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) 5 13040) :=
  EmptyBox.join 2 21869 case41llrrlrlllllrrlrl case41llrrlrlllllrrlrr

theorem case41llrrlrlllllrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) 20 6333) :=
  EmptyBox.join 5 13040 case41llrrlrlllllrrll case41llrrlrlllllrrlr

theorem case41llrrlrlllllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) 2 20375) :=
  EmptyBox.join 20 6333 case41llrrlrlllllrrl case41llrrlrlllllrrr

theorem case41llrrlrlllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 3 12428) :=
  EmptyBox.join 2 20375 case41llrrlrlllllrl case41llrrlrlllllrr

theorem case41llrrlrlllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) :=
  EmptyBox.join 3 12428 case41llrrlrllllll case41llrrlrlllllr

theorem case41llrrlrllllrlrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) 29 20973) :=
  EmptyBox.join 20 1698 case41llrrlrllllrlrllrl case41llrrlrllllrlrllrr

theorem case41llrrlrllllrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) :=
  EmptyBox.join 29 20973 case41llrrlrllllrlrlll case41llrrlrllllrlrllr

theorem case41llrrlrllllrlrlrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) 19 9690) 3 13721) 5 12923) :=
  EmptyBox.join 4 17437 case41llrrlrllllrlrlrllrl case41llrrlrllllrlrlrllrr

theorem case41llrrlrllllrlrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) 19 9690) 3 13721) :=
  EmptyBox.join 5 12923 case41llrrlrllllrlrlrlll case41llrrlrllllrlrlrllr

theorem case41llrrlrllllrlrlrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) 19 9690) 3 13721) :=
  EmptyBox.join 5 12824 case41llrrlrllllrlrlrlrl case41llrrlrllllrlrlrlrr

theorem case41llrrlrllllrlrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) 19 9690) :=
  EmptyBox.join 3 13721 case41llrrlrllllrlrlrll case41llrrlrllllrlrlrlr

theorem case41llrrlrllllrlrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) 20 3357) :=
  EmptyBox.join 19 9690 case41llrrlrllllrlrlrl case41llrrlrllllrlrlrr

theorem case41llrrlrllllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) 20 7285) :=
  EmptyBox.join 20 3357 case41llrrlrllllrlrll case41llrrlrllllrlrlr

theorem case41llrrlrllllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11793) :=
  EmptyBox.join 20 7285 case41llrrlrllllrlrl case41llrrlrllllrlrr

theorem case41llrrlrllllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) :=
  EmptyBox.join 3 11793 case41llrrlrllllrll case41llrrlrllllrlr

theorem case41llrrlrllllrrrlrrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) 20 2102) 29 21168) 3 13698) 2 21415) 19 7331) :=
  EmptyBox.join 5 13066 case41llrrlrllllrrrlrrrlll case41llrrlrllllrrrlrrrllr

theorem case41llrrlrllllrrrlrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) 20 2102) 29 21168) 3 13698) 2 21415) :=
  EmptyBox.join 19 7331 case41llrrlrllllrrrlrrrll case41llrrlrllllrrrlrrrlr

theorem case41llrrlrllllrrrlrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) 20 2102) 29 21168) 3 13698) :=
  EmptyBox.join 2 21415 case41llrrlrllllrrrlrrrl case41llrrlrllllrrrlrrrr

theorem case41llrrlrllllrrrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) 20 2102) 29 21168) :=
  EmptyBox.join 3 13698 case41llrrlrllllrrrlrrl case41llrrlrllllrrrlrrr

theorem case41llrrlrllllrrrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) 20 2102) :=
  EmptyBox.join 29 21168 case41llrrlrllllrrrlrl case41llrrlrllllrrrlrr

theorem case41llrrlrllllrrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) 20 4922) :=
  EmptyBox.join 20 2102 case41llrrlrllllrrrll case41llrrlrllllrrrlr

theorem case41llrrlrllllrrr : EmptyBox (config 16 41) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) 3 11753) :=
  EmptyBox.join 20 4922 case41llrrlrllllrrrl case41llrrlrllllrrrr

theorem case41llrrlrllllrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) 2 19777) :=
  EmptyBox.join 3 11753 case41llrrlrllllrrl case41llrrlrllllrrr

theorem case41llrrlrllllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15293) :=
  EmptyBox.join 2 19777 case41llrrlrllllrl case41llrrlrllllrr

theorem case41llrrlrllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) :=
  EmptyBox.join 4 15293 case41llrrlrlllll case41llrrlrllllr

theorem case41llrrlrlllrlrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 20 7002) :=
  EmptyBox.join 1 9503 case41llrrlrlllrlrlll case41llrrlrlllrlrllr

theorem case41llrrlrlllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) :=
  EmptyBox.join 20 7002 case41llrrlrlllrlrll case41llrrlrlllrlrlr

theorem case41llrrlrlllrlrrllrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) 1 8660) 20 6944) 2 21936) :=
  EmptyBox.join 5 16822 case41llrrlrlllrlrrllrlll case41llrrlrlllrlrrllrllr

theorem case41llrrlrlllrlrrllrlrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) 1 8660) 20 6944) 2 21936) 5 17022) :=
  EmptyBox.join 4 13708 case41llrrlrlllrlrrllrlrll case41llrrlrlllrlrrllrlrlr

theorem case41llrrlrlllrlrrllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) 1 8660) 20 6944) 2 21936) :=
  EmptyBox.join 5 17022 case41llrrlrlllrlrrllrlrl case41llrrlrlllrlrrllrlrr

theorem case41llrrlrlllrlrrllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) 1 8660) 20 6944) :=
  EmptyBox.join 2 21936 case41llrrlrlllrlrrllrll case41llrrlrlllrlrrllrlr

theorem case41llrrlrlllrlrrllr : EmptyBox (config 16 41) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) 1 8660) :=
  EmptyBox.join 20 6944 case41llrrlrlllrlrrllrl case41llrrlrlllrlrrllrr

theorem case41llrrlrlllrlrrll : EmptyBox (config 16 41) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) 19 11171) :=
  EmptyBox.join 1 8660 case41llrrlrlllrlrrlll case41llrrlrlllrlrrllr

theorem case41llrrlrlllrlrrl : EmptyBox (config 16 41) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) 28 58586) :=
  EmptyBox.join 19 11171 case41llrrlrlllrlrrll case41llrrlrlllrlrrlr

theorem case41llrrlrlllrlrr : EmptyBox (config 16 41) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) 2 20375) :=
  EmptyBox.join 28 58586 case41llrrlrlllrlrrl case41llrrlrlllrlrrr

theorem case41llrrlrlllrlr : EmptyBox (config 16 41) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 11168) :=
  EmptyBox.join 2 20375 case41llrrlrlllrlrl case41llrrlrlllrlrr

theorem case41llrrlrlllrl : EmptyBox (config 16 41) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) :=
  EmptyBox.join 3 11168 case41llrrlrlllrll case41llrrlrlllrlr

theorem case41llrrlrlllrrrlllll : EmptyBox (config 16 41) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 41)) 4 19005) 5 19005) 4 11023) 5 11023) 20 11012) 3 6964) 2 23265) 29 48790) 28 81685) 5 15242) 4 15653) 3 9732) 19 13354) 2 20375) 5 16903) 20 7962) 3 13590) :=
  EmptyBox.join 29 28728 case41llrrlrlllrrrllllll case41llrrlrlllrrrlllllr
