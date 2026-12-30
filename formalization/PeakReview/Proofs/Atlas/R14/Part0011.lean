module

public import PeakReview.Proofs.Atlas.R14.Tests0000
public import PeakReview.Proofs.Atlas.R14.Tests0001
public import PeakReview.Proofs.Atlas.R14.Tests0002
public import PeakReview.Proofs.Atlas.R14.Tests0003
public import PeakReview.Proofs.Atlas.R14.Tests0004
public import PeakReview.Proofs.Atlas.R14.Tests0005
public import PeakReview.Proofs.Atlas.R14.Tests0006
public import PeakReview.Proofs.Atlas.R14.Tests0007
public import PeakReview.Proofs.Atlas.R14.Tests0008
public import PeakReview.Proofs.Atlas.R14.Tests0009
public import PeakReview.Proofs.Atlas.R14.Tests0010
public import PeakReview.Proofs.Atlas.R14.Tests0011

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R14

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllrlr : EmptyBox (config 14 0) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 5 6393) :=
  EmptyBox.join 4 5780 case00lllrlrl case00lllrlrr

theorem case00lllrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) :=
  EmptyBox.join 5 6393 case00lllrll case00lllrlr

theorem case00lllrrll : EmptyBox (config 14 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) :=
  EmptyBox.join 29 28728 case00lllrrlll case00lllrrllr

theorem case00lllrrlr : EmptyBox (config 14 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 2 29753) :=
  EmptyBox.join 5 14651 case00lllrrlrl case00lllrrlrr

theorem case00lllrrl : EmptyBox (config 14 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) :=
  EmptyBox.join 2 29753 case00lllrrll case00lllrrlr

theorem case00lllrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) :=
  EmptyBox.join 4 5780 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 14 0) (setLo (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) :=
  EmptyBox.join 5 11023 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 14 0) (setHi (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 2 25887 case00llll case00lllr

theorem case00llrrllr : EmptyBox (config 14 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) 2 25887) :=
  EmptyBox.join 5 26988 case00llrrllrl case00llrrllrr

theorem case00llrrll : EmptyBox (config 14 0) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) 29 32722) :=
  EmptyBox.join 2 25887 case00llrrlll case00llrrllr

theorem case00llrrl : EmptyBox (config 14 0) (setHi (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7058) :=
  EmptyBox.join 29 32722 case00llrrll case00llrrlr

theorem case00llrr : EmptyBox (config 14 0) (setLo (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 29 21086) :=
  EmptyBox.join 4 7058 case00llrrl case00llrrr

theorem case00llr : EmptyBox (config 14 0) (setLo (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 29 21086 case00llrl case00llrr

theorem case00ll : EmptyBox (config 14 0) (setHi (setHi (seed (config 14 0)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case00lll case00llr

theorem case00lrlrlll : EmptyBox (config 14 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) 20 14060) :=
  EmptyBox.join 5 6393 case00lrlrllll case00lrlrlllr

theorem case00lrlrll : EmptyBox (config 14 0) (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 7661) :=
  EmptyBox.join 20 14060 case00lrlrlll case00lrlrllr

theorem case00lrlrl : EmptyBox (config 14 0) (setHi (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) :=
  EmptyBox.join 4 7661 case00lrlrll case00lrlrlr

theorem case00lrlr : EmptyBox (config 14 0) (setLo (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) 2 25887) :=
  EmptyBox.join 5 11023 case00lrlrl case00lrlrr

theorem case00lrl : EmptyBox (config 14 0) (setHi (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 2 25887 case00lrll case00lrlr

theorem case00lr : EmptyBox (config 14 0) (setLo (setHi (seed (config 14 0)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case00lrl case00lrr

theorem case00l : EmptyBox (config 14 0) (setHi (seed (config 14 0)) 4 13763) :=
  EmptyBox.join 29 48790 case00ll case00lr

theorem case00 : EmptyBox (config 14 0) (seed (config 14 0)) :=
  EmptyBox.join 4 13763 case00l case00r

theorem done00 : rejects (config 14 0) := EmptyBox.done case00

theorem case04llll : EmptyBox (config 14 4) (setHi (setHi (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) 2 25887) :=
  EmptyBox.join 5 11023 case04lllll case04llllr

theorem case04lll : EmptyBox (config 14 4) (setHi (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 2 25887 case04llll case04lllr

theorem case04ll : EmptyBox (config 14 4) (setHi (setHi (seed (config 14 4)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case04lll case04llr

theorem case04l : EmptyBox (config 14 4) (setHi (seed (config 14 4)) 4 13763) :=
  EmptyBox.join 29 48790 case04ll case04lr

theorem case04 : EmptyBox (config 14 4) (seed (config 14 4)) :=
  EmptyBox.join 4 13763 case04l case04r

theorem done04 : rejects (config 14 4) := EmptyBox.done case04

theorem case08llll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 5 10439) :=
  EmptyBox.join 4 7223 case08lllll case08llllr

theorem case08lll : EmptyBox (config 14 8) (setHi (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) :=
  EmptyBox.join 5 10439 case08llll case08lllr

theorem case08llrllllll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) :=
  EmptyBox.join 5 3708 case08llrlllllll case08llrllllllr

theorem case08llrlllllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) 4 3356) :=
  EmptyBox.join 29 60426 case08llrlllllrl case08llrlllllrr

theorem case08llrlllll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) :=
  EmptyBox.join 4 3356 case08llrllllll case08llrlllllr

theorem case08llrllllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) 5 6393) :=
  EmptyBox.join 2 23265 case08llrllllrl case08llrllllrr

theorem case08llrllll : EmptyBox (config 14 8) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) :=
  EmptyBox.join 5 6393 case08llrlllll case08llrllllr

theorem case08llrlllr : EmptyBox (config 14 8) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) 4 5786) :=
  EmptyBox.join 29 60426 case08llrlllrl case08llrlllrr

theorem case08llrlll : EmptyBox (config 14 8) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) 29 76494) :=
  EmptyBox.join 4 5786 case08llrllll case08llrlllr

theorem case08llrll : EmptyBox (config 14 8) (setHi (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) 5 11023) :=
  EmptyBox.join 29 76494 case08llrlll case08llrllr

theorem case08llrl : EmptyBox (config 14 8) (setHi (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) 4 9975) :=
  EmptyBox.join 5 11023 case08llrll case08llrlr

theorem case08llr : EmptyBox (config 14 8) (setLo (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) 29 48790) :=
  EmptyBox.join 4 9975 case08llrl case08llrr

theorem case08ll : EmptyBox (config 14 8) (setHi (setHi (seed (config 14 8)) 4 17198) 5 19005) :=
  EmptyBox.join 29 48790 case08lll case08llr

theorem case08l : EmptyBox (config 14 8) (setHi (seed (config 14 8)) 4 17198) :=
  EmptyBox.join 5 19005 case08ll case08lr

theorem case08 : EmptyBox (config 14 8) (seed (config 14 8)) :=
  EmptyBox.join 4 17198 case08l case08r

theorem done08 : rejects (config 14 8) := EmptyBox.done case08

theorem case12lllllll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) 5 6055) :=
  EmptyBox.join 4 3033 case12llllllll case12lllllllr

theorem case12llllll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) 4 7222) :=
  EmptyBox.join 5 6055 case12lllllll case12llllllr

theorem case12lllll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) 2 25887) :=
  EmptyBox.join 4 7222 case12llllll case12lllllr

theorem case12llll : EmptyBox (config 14 12) (setHi (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 5 10439) :=
  EmptyBox.join 2 25887 case12lllll case12llllr

theorem case12lll : EmptyBox (config 14 12) (setHi (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) :=
  EmptyBox.join 5 10439 case12llll case12lllr

theorem case12llrlll : EmptyBox (config 14 12) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) 29 76494) :=
  EmptyBox.join 4 5784 case12llrllll case12llrlllr

theorem case12llrll : EmptyBox (config 14 12) (setHi (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) 5 10501) :=
  EmptyBox.join 29 76494 case12llrlll case12llrllr

theorem case12llrl : EmptyBox (config 14 12) (setHi (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) 4 9973) :=
  EmptyBox.join 5 10501 case12llrll case12llrlr

theorem case12llr : EmptyBox (config 14 12) (setLo (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) 29 48790) :=
  EmptyBox.join 4 9973 case12llrl case12llrr

theorem case12ll : EmptyBox (config 14 12) (setHi (setHi (seed (config 14 12)) 4 17195) 5 19005) :=
  EmptyBox.join 29 48790 case12lll case12llr

theorem case12l : EmptyBox (config 14 12) (setHi (seed (config 14 12)) 4 17195) :=
  EmptyBox.join 5 19005 case12ll case12lr

theorem case12 : EmptyBox (config 14 12) (seed (config 14 12)) :=
  EmptyBox.join 4 17195 case12l case12r

theorem done12 : rejects (config 14 12) := EmptyBox.done case12

theorem case20lllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) 5 7360) :=
  EmptyBox.join 2 8347 case20llllll case20lllllr

theorem case20llll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 10527) :=
  EmptyBox.join 5 7360 case20lllll case20llllr

theorem case20lll : EmptyBox (config 14 20) (setHi (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) :=
  EmptyBox.join 4 10527 case20llll case20lllr

theorem case20llrllllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 5 5624) :=
  EmptyBox.join 4 3708 case20llrlllllll case20llrllllllr

theorem case20llrlllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) :=
  EmptyBox.join 5 5624 case20llrllllll case20llrlllllr

theorem case20llrllllrl : EmptyBox (config 14 20) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) 20 14060) :=
  EmptyBox.join 5 5624 case20llrllllrll case20llrllllrlr

theorem case20llrllllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 4 6393) :=
  EmptyBox.join 20 14060 case20llrllllrl case20llrllllrr

theorem case20llrllll : EmptyBox (config 14 20) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) :=
  EmptyBox.join 4 6393 case20llrlllll case20llrllllr

theorem case20llrlll : EmptyBox (config 14 20) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) :=
  EmptyBox.join 29 76494 case20llrllll case20llrlllr

theorem case20llrllrlll : EmptyBox (config 14 20) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) 5 5624) :=
  EmptyBox.join 4 6393 case20llrllrllll case20llrllrlllr

theorem case20llrllrll : EmptyBox (config 14 20) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) 29 60426) :=
  EmptyBox.join 5 5624 case20llrllrlll case20llrllrllr

theorem case20llrllrl : EmptyBox (config 14 20) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) 29 76494) :=
  EmptyBox.join 29 60426 case20llrllrll case20llrllrlr

theorem case20llrllr : EmptyBox (config 14 20) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) 2 9503) :=
  EmptyBox.join 29 76494 case20llrllrl case20llrllrr

theorem case20llrll : EmptyBox (config 14 20) (setHi (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) 5 9697) :=
  EmptyBox.join 2 9503 case20llrlll case20llrllr

theorem case20llrl : EmptyBox (config 14 20) (setHi (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) 4 11023) :=
  EmptyBox.join 5 9697 case20llrll case20llrlr

theorem case20llr : EmptyBox (config 14 20) (setLo (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) 29 48790) :=
  EmptyBox.join 4 11023 case20llrl case20llrr

theorem case20ll : EmptyBox (config 14 20) (setHi (setHi (seed (config 14 20)) 4 19005) 5 17525) :=
  EmptyBox.join 29 48790 case20lll case20llr

theorem case20l : EmptyBox (config 14 20) (setHi (seed (config 14 20)) 4 19005) :=
  EmptyBox.join 5 17525 case20ll case20lr

theorem case20 : EmptyBox (config 14 20) (seed (config 14 20)) :=
  EmptyBox.join 4 19005 case20l case20r

theorem done20 : rejects (config 14 20) := EmptyBox.done case20

theorem case28lllllllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3802) :=
  EmptyBox.join 2 3533 case28lllllllrll case28lllllllrlr

theorem case28lllllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) :=
  EmptyBox.join 5 3802 case28lllllllrl case28lllllllrr

theorem case28lllllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) :=
  EmptyBox.join 4 6393 case28llllllll case28lllllllr

theorem case28llllllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) :=
  EmptyBox.join 2 10872 case28llllllrlll case28llllllrllr

theorem case28llllllrlrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) 3 9503) 1 24244) 4 3708) 2 12393) :=
  EmptyBox.join 5 6306 case28llllllrlrrrrrl case28llllllrlrrrrrr

theorem case28llllllrlrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) 3 9503) 1 24244) 4 3708) :=
  EmptyBox.join 2 12393 case28llllllrlrrrrl case28llllllrlrrrrr

theorem case28llllllrlrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) 3 9503) 1 24244) :=
  EmptyBox.join 4 3708 case28llllllrlrrrl case28llllllrlrrrr

theorem case28llllllrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) 3 9503) :=
  EmptyBox.join 1 24244 case28llllllrlrrl case28llllllrlrrr

theorem case28llllllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 3775) :=
  EmptyBox.join 3 9503 case28llllllrlrl case28llllllrlrr

theorem case28llllllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) :=
  EmptyBox.join 5 3775 case28llllllrll case28llllllrlr

theorem case28llllllrrllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 4 9078) :=
  EmptyBox.join 3 9503 case28llllllrrlllll case28llllllrrllllr

theorem case28llllllrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) :=
  EmptyBox.join 4 9078 case28llllllrrllll case28llllllrrlllr

theorem case28llllllrrllrrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 3 9503) 1 25887) 29 32858) 29 46228) :=
  EmptyBox.join 4 9078 case28llllllrrllrrlrrl case28llllllrrllrrlrrr

theorem case28llllllrrllrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 3 9503) 1 25887) 29 32858) :=
  EmptyBox.join 29 46228 case28llllllrrllrrlrl case28llllllrrllrrlrr

theorem case28llllllrrllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 3 9503) 1 25887) :=
  EmptyBox.join 29 32858 case28llllllrrllrrll case28llllllrrllrrlr

theorem case28llllllrrllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 3 9503) 1 25887) :=
  EmptyBox.join 4 9078 case28llllllrrllrrrl case28llllllrrllrrrr

theorem case28llllllrrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) 3 9503) :=
  EmptyBox.join 1 25887 case28llllllrrllrrl case28llllllrrllrrr

theorem case28llllllrrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 5 2956) :=
  EmptyBox.join 3 9503 case28llllllrrllrl case28llllllrrllrr

theorem case28llllllrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) :=
  EmptyBox.join 5 2956 case28llllllrrlll case28llllllrrllr

theorem case28llllllrrlrrlllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) 29 32858) 29 46228) 5 2956) :=
  EmptyBox.join 29 51420 case28llllllrrlrrlllrrrl case28llllllrrlrrlllrrrr

theorem case28llllllrrlrrlllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) 29 32858) 29 46228) :=
  EmptyBox.join 5 2956 case28llllllrrlrrlllrrl case28llllllrrlrrlllrrr

theorem case28llllllrrlrrlllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) 29 32858) :=
  EmptyBox.join 29 46228 case28llllllrrlrrlllrl case28llllllrrlrrlllrr

theorem case28llllllrrlrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) :=
  EmptyBox.join 29 32858 case28llllllrrlrrllll case28llllllrrlrrlllr

theorem case28llllllrrlrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) :=
  EmptyBox.join 20 6202 case28llllllrrlrrlll case28llllllrrlrrllr

theorem case28llllllrrlrrlrlllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) 1 28822) 20 6202) 5 2956) 29 32858) 29 46228) :=
  EmptyBox.join 29 51456 case28llllllrrlrrlrlllrrrl case28llllllrrlrrlrlllrrrr

theorem case28llllllrrlrrlrlllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) 1 28822) 20 6202) 5 2956) 29 32858) :=
  EmptyBox.join 29 46228 case28llllllrrlrrlrlllrrl case28llllllrrlrrlrlllrrr

theorem case28llllllrrlrrlrlllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) 1 28822) 20 6202) 5 2956) :=
  EmptyBox.join 29 32858 case28llllllrrlrrlrlllrl case28llllllrrlrrlrlllrr

theorem case28llllllrrlrrlrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) 1 28822) 20 6202) :=
  EmptyBox.join 5 2956 case28llllllrrlrrlrllll case28llllllrrlrrlrlllr

theorem case28llllllrrlrrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) 1 28822) :=
  EmptyBox.join 20 6202 case28llllllrrlrrlrlll case28llllllrrlrrlrllr

theorem case28llllllrrlrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 2 13872) :=
  EmptyBox.join 1 28822 case28llllllrrlrrlrll case28llllllrrlrrlrlr

theorem case28llllllrrlrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) :=
  EmptyBox.join 2 13872 case28llllllrrlrrlrl case28llllllrrlrrlrr

theorem case28llllllrrlrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) :=
  EmptyBox.join 1 25887 case28llllllrrlrrll case28llllllrrlrrlr

theorem case28llllllrrlrrrrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) 2 14162) 20 3812) :=
  EmptyBox.join 1 28777 case28llllllrrlrrrrllrl case28llllllrrlrrrrllrr

theorem case28llllllrrlrrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) 2 14162) :=
  EmptyBox.join 20 3812 case28llllllrrlrrrrlll case28llllllrrlrrrrllr

theorem case28llllllrrlrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) 20 6202) :=
  EmptyBox.join 2 14162 case28llllllrrlrrrrll case28llllllrrlrrrrlr

theorem case28llllllrrlrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) 1 25887) :=
  EmptyBox.join 20 6202 case28llllllrrlrrrrl case28llllllrrlrrrrr

theorem case28llllllrrlrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) 4 9078) :=
  EmptyBox.join 1 25887 case28llllllrrlrrrl case28llllllrrlrrrr

theorem case28llllllrrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) 3 9503) :=
  EmptyBox.join 4 9078 case28llllllrrlrrl case28llllllrrlrrr

theorem case28llllllrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 2 11390) :=
  EmptyBox.join 3 9503 case28llllllrrlrl case28llllllrrlrr

theorem case28llllllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) :=
  EmptyBox.join 2 11390 case28llllllrrll case28llllllrrlr

theorem case28llllllrrrrrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12191) 20 6202) :=
  EmptyBox.join 4 9078 case28llllllrrrrrrllll case28llllllrrrrrrlllr

theorem case28llllllrrrrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12191) :=
  EmptyBox.join 20 6202 case28llllllrrrrrrlll case28llllllrrrrrrllr

theorem case28llllllrrrrrrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12191) 20 6202) 2 14260) :=
  EmptyBox.join 4 9078 case28llllllrrrrrrlrlll case28llllllrrrrrrlrllr

theorem case28llllllrrrrrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12191) 20 6202) :=
  EmptyBox.join 2 14260 case28llllllrrrrrrlrll case28llllllrrrrrrlrlr

theorem case28llllllrrrrrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12191) :=
  EmptyBox.join 20 6202 case28llllllrrrrrrlrl case28llllllrrrrrrlrr

theorem case28llllllrrrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) :=
  EmptyBox.join 2 12191 case28llllllrrrrrrll case28llllllrrrrrrlr

theorem case28llllllrrrrrrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 3 13494) 20 6202) :=
  EmptyBox.join 4 9078 case28llllllrrrrrrrllll case28llllllrrrrrrrlllr

theorem case28llllllrrrrrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 3 13494) :=
  EmptyBox.join 20 6202 case28llllllrrrrrrrlll case28llllllrrrrrrrllr

theorem case28llllllrrrrrrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 3 13494) :=
  EmptyBox.join 4 9078 case28llllllrrrrrrrlrl case28llllllrrrrrrrlrr

theorem case28llllllrrrrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) :=
  EmptyBox.join 3 13494 case28llllllrrrrrrrll case28llllllrrrrrrrlr

theorem case28llllllrrrrrrrrllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 1 28816) 20 6202) 4 9078) 20 3812) 2 13985) :=
  EmptyBox.join 1 27586 case28llllllrrrrrrrrllrrll case28llllllrrrrrrrrllrrlr

theorem case28llllllrrrrrrrrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 1 28816) 20 6202) 4 9078) 20 3812) :=
  EmptyBox.join 2 13985 case28llllllrrrrrrrrllrrl case28llllllrrrrrrrrllrrr

theorem case28llllllrrrrrrrrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 1 28816) 20 6202) 4 9078) :=
  EmptyBox.join 20 3812 case28llllllrrrrrrrrllrl case28llllllrrrrrrrrllrr

theorem case28llllllrrrrrrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 1 28816) 20 6202) :=
  EmptyBox.join 4 9078 case28llllllrrrrrrrrlll case28llllllrrrrrrrrllr

theorem case28llllllrrrrrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) 1 28816) :=
  EmptyBox.join 20 6202 case28llllllrrrrrrrrll case28llllllrrrrrrrrlr

theorem case28llllllrrrrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) 2 12247) :=
  EmptyBox.join 1 28816 case28llllllrrrrrrrrl case28llllllrrrrrrrrr

theorem case28llllllrrrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) 1 25887) :=
  EmptyBox.join 2 12247 case28llllllrrrrrrrl case28llllllrrrrrrrr

theorem case28llllllrrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) 29 45504) :=
  EmptyBox.join 1 25887 case28llllllrrrrrrl case28llllllrrrrrrr

theorem case28llllllrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) 29 32858) :=
  EmptyBox.join 29 45504 case28llllllrrrrrl case28llllllrrrrrr

theorem case28llllllrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) 3 9503) :=
  EmptyBox.join 29 32858 case28llllllrrrrl case28llllllrrrrr

theorem case28llllllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) 5 5097) :=
  EmptyBox.join 3 9503 case28llllllrrrl case28llllllrrrr

theorem case28llllllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) 4 6393) :=
  EmptyBox.join 5 5097 case28llllllrrl case28llllllrrr

theorem case28llllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 2 6881) :=
  EmptyBox.join 4 6393 case28llllllrl case28llllllrr

theorem case28llllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) :=
  EmptyBox.join 2 6881 case28lllllll case28llllllr

theorem case28lllllrllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 4 3708) :=
  EmptyBox.join 2 3991 case28lllllrllllrl case28lllllrllllrr

theorem case28lllllrllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) :=
  EmptyBox.join 4 3708 case28lllllrlllll case28lllllrllllr

theorem case28lllllrlllrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) 4 8671) 5 2699) :=
  EmptyBox.join 29 66290 case28lllllrlllrllrl case28lllllrlllrllrr

theorem case28lllllrlllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) 4 8671) :=
  EmptyBox.join 5 2699 case28lllllrlllrlll case28lllllrlllrllr

theorem case28lllllrlllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) :=
  EmptyBox.join 4 8671 case28lllllrlllrll case28lllllrlllrlr

theorem case28lllllrlllrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) 4 9078) 5 2977) :=
  EmptyBox.join 1 25887 case28lllllrlllrrlrl case28lllllrlllrrlrr

theorem case28lllllrlllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) 4 9078) :=
  EmptyBox.join 5 2977 case28lllllrlllrrll case28lllllrlllrrlr

theorem case28lllllrlllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 2 3991) :=
  EmptyBox.join 4 9078 case28lllllrlllrrl case28lllllrlllrrr

theorem case28lllllrlllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) :=
  EmptyBox.join 2 3991 case28lllllrlllrl case28lllllrlllrr

theorem case28lllllrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) :=
  EmptyBox.join 4 6393 case28lllllrllll case28lllllrlllr

theorem case28lllllrllrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 2 10872) :=
  EmptyBox.join 4 3708 case28lllllrllrllll case28lllllrllrlllr

theorem case28lllllrllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) :=
  EmptyBox.join 2 10872 case28lllllrllrlll case28lllllrllrllr

theorem case28lllllrllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) :=
  EmptyBox.join 29 66290 case28lllllrllrll case28lllllrllrlr

theorem case28lllllrllrrlrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 3 9503) 2 12393) 1 25887) 2 9980) :=
  EmptyBox.join 4 9078 case28lllllrllrrlrllll case28lllllrllrrlrlllr

theorem case28lllllrllrrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 3 9503) 2 12393) 1 25887) :=
  EmptyBox.join 2 9980 case28lllllrllrrlrlll case28lllllrllrrlrllr

theorem case28lllllrllrrlrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 3 9503) 2 12393) 1 25887) :=
  EmptyBox.join 4 9078 case28lllllrllrrlrlrl case28lllllrllrrlrlrr

theorem case28lllllrllrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 3 9503) 2 12393) :=
  EmptyBox.join 1 25887 case28lllllrllrrlrll case28lllllrllrrlrlr

theorem case28lllllrllrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) 3 9503) :=
  EmptyBox.join 2 12393 case28lllllrllrrlrl case28lllllrllrrlrr

theorem case28lllllrllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) 29 66290) :=
  EmptyBox.join 3 9503 case28lllllrllrrll case28lllllrllrrlr

theorem case28lllllrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) 4 6393) :=
  EmptyBox.join 29 66290 case28lllllrllrrl case28lllllrllrrr

theorem case28lllllrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 2 6881) :=
  EmptyBox.join 4 6393 case28lllllrllrl case28lllllrllrr

theorem case28lllllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) :=
  EmptyBox.join 2 6881 case28lllllrlll case28lllllrllr

theorem case28lllllrlrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) 2 9503) 2 5512) 29 66290) :=
  EmptyBox.join 4 9078 case28lllllrlrrllll case28lllllrlrrlllr

theorem case28lllllrlrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) 2 9503) 2 5512) :=
  EmptyBox.join 29 66290 case28lllllrlrrlll case28lllllrlrrllr

theorem case28lllllrlrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) 2 9503) 2 5512) 29 66290) :=
  EmptyBox.join 1 25887 case28lllllrlrrlrll case28lllllrlrrlrlr

theorem case28lllllrlrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) 2 9503) 2 5512) :=
  EmptyBox.join 29 66290 case28lllllrlrrlrl case28lllllrlrrlrr

theorem case28lllllrlrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) 2 9503) :=
  EmptyBox.join 2 5512 case28lllllrlrrll case28lllllrlrrlr

theorem case28lllllrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) 4 6393) :=
  EmptyBox.join 2 9503 case28lllllrlrrl case28lllllrlrrr

theorem case28lllllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) 5 5212) :=
  EmptyBox.join 4 6393 case28lllllrlrl case28lllllrlrr

theorem case28lllllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) 29 80624) :=
  EmptyBox.join 5 5212 case28lllllrll case28lllllrlr

theorem case28lllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 55910) :=
  EmptyBox.join 29 80624 case28lllllrl case28lllllrr

theorem case28lllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) :=
  EmptyBox.join 29 55910 case28llllll case28lllllr

theorem case28llllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) 29 76494) :=
  EmptyBox.join 4 6393 case28llllrrll case28llllrrlr

theorem case28llllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) :=
  EmptyBox.join 29 76494 case28llllrrl case28llllrrr

theorem case28llllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) :=
  EmptyBox.join 29 48790 case28llllrl case28llllrr

theorem case28llll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) :=
  EmptyBox.join 5 8987 case28lllll case28llllr

theorem case28lllrllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) :=
  EmptyBox.join 4 14941 case28lllrlllll case28lllrllllr

theorem case28lllrlllrlrllrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 4 13708) 2 10078) 29 35098) 29 47443) 1 25887) :=
  EmptyBox.join 20 6202 case28lllrlllrlrllrrrrl case28lllrlllrlrllrrrrr

theorem case28lllrlllrlrllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 4 13708) 2 10078) 29 35098) 29 47443) :=
  EmptyBox.join 1 25887 case28lllrlllrlrllrrrl case28lllrlllrlrllrrrr

theorem case28lllrlllrlrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 4 13708) 2 10078) 29 35098) :=
  EmptyBox.join 29 47443 case28lllrlllrlrllrrl case28lllrlllrlrllrrr

theorem case28lllrlllrlrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 4 13708) 2 10078) :=
  EmptyBox.join 29 35098 case28lllrlllrlrllrl case28lllrlllrlrllrr

theorem case28lllrlllrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 4 13708) :=
  EmptyBox.join 2 10078 case28lllrlllrlrlll case28lllrlllrlrllr

theorem case28lllrlllrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) :=
  EmptyBox.join 4 13708 case28lllrlllrlrll case28lllrlllrlrlr

theorem case28lllrlllrlrrlrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 20 6202) 20 3812) 1 25887) 1 29005) :=
  EmptyBox.join 4 13656 case28lllrlllrlrrlrrll case28lllrlllrlrrlrrlr

theorem case28lllrlllrlrrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 20 6202) 20 3812) 1 25887) :=
  EmptyBox.join 1 29005 case28lllrlllrlrrlrrl case28lllrlllrlrrlrrr

theorem case28lllrlllrlrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 20 6202) 20 3812) :=
  EmptyBox.join 1 25887 case28lllrlllrlrrlrl case28lllrlllrlrrlrr

theorem case28lllrlllrlrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) 20 6202) :=
  EmptyBox.join 20 3812 case28lllrlllrlrrll case28lllrlllrlrrlr

theorem case28lllrlllrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) 2 12393) :=
  EmptyBox.join 20 6202 case28lllrlllrlrrl case28lllrlllrlrrr

theorem case28lllrlllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 9287) :=
  EmptyBox.join 2 12393 case28lllrlllrlrl case28lllrlllrlrr

theorem case28lllrlllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) :=
  EmptyBox.join 3 9287 case28lllrlllrll case28lllrlllrlr

theorem case28lllrlllrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 6909) 20 6202) :=
  EmptyBox.join 2 12393 case28lllrlllrrrll case28lllrlllrrrlr

theorem case28lllrlllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) 3 6909) :=
  EmptyBox.join 20 6202 case28lllrlllrrrl case28lllrlllrrrr

theorem case28lllrlllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) 4 15653) :=
  EmptyBox.join 3 6909 case28lllrlllrrl case28lllrlllrrr

theorem case28lllrlllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 2 6881) :=
  EmptyBox.join 4 15653 case28lllrlllrl case28lllrlllrr

theorem case28lllrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) :=
  EmptyBox.join 2 6881 case28lllrllll case28lllrlllr

theorem case28lllrllrrllrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 2 5512) 1 25887) :=
  EmptyBox.join 4 13181 case28lllrllrrllrlrll case28lllrllrrllrlrlr

theorem case28lllrllrrllrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 2 5512) 1 25887) :=
  EmptyBox.join 20 3812 case28lllrllrrllrlrrl case28lllrllrrllrlrrr

theorem case28lllrllrrllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 2 5512) :=
  EmptyBox.join 1 25887 case28lllrllrrllrlrl case28lllrllrrllrlrr

theorem case28lllrllrrllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) :=
  EmptyBox.join 2 5512 case28lllrllrrllrll case28lllrllrrllrlr

theorem case28lllrllrrllrrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 4 13146) :=
  EmptyBox.join 5 7402 case28lllrllrrllrrrllll case28lllrllrrllrrrlllr

theorem case28lllrllrrllrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) :=
  EmptyBox.join 4 13146 case28lllrllrrllrrrlll case28lllrllrrllrrrllr

theorem case28lllrllrrllrrrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 4 13155) 1 29462) :=
  EmptyBox.join 2 11191 case28lllrllrrllrrrlrlll case28lllrllrrllrrrlrllr

theorem case28lllrllrrllrrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 4 13155) :=
  EmptyBox.join 1 29462 case28lllrllrrllrrrlrll case28lllrllrrllrrrlrlr

theorem case28lllrllrrllrrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) :=
  EmptyBox.join 4 13155 case28lllrllrrllrrrlrl case28lllrllrrllrrrlrr

theorem case28lllrllrrllrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) :=
  EmptyBox.join 1 25887 case28lllrllrrllrrrll case28lllrllrrllrrrlr

theorem case28lllrllrrllrrrrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 1 29680) 2 14081) 4 13336) :=
  EmptyBox.join 1 28087 case28lllrllrrllrrrrrllll case28lllrllrrllrrrrrlllr

theorem case28lllrllrrllrrrrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 1 29680) 2 14081) :=
  EmptyBox.join 4 13336 case28lllrllrrllrrrrrlll case28lllrllrrllrrrrrllr

theorem case28lllrllrrllrrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) 1 29680) :=
  EmptyBox.join 2 14081 case28lllrllrrllrrrrrll case28lllrllrrllrrrrrlr

theorem case28lllrllrrllrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) 1 25887) :=
  EmptyBox.join 1 29680 case28lllrllrrllrrrrrl case28lllrllrrllrrrrrr

theorem case28lllrllrrllrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) 2 12413) :=
  EmptyBox.join 1 25887 case28lllrllrrllrrrrl case28lllrllrrllrrrrr

theorem case28lllrllrrllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) 20 3812) :=
  EmptyBox.join 2 12413 case28lllrllrrllrrrl case28lllrllrrllrrrr

theorem case28lllrllrrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) 2 9503) :=
  EmptyBox.join 20 3812 case28lllrllrrllrrl case28lllrllrrllrrr

theorem case28lllrllrrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 3 9503) :=
  EmptyBox.join 2 9503 case28lllrllrrllrl case28lllrllrrllrr

theorem case28lllrllrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) :=
  EmptyBox.join 3 9503 case28lllrllrrlll case28lllrllrrllr

theorem case28lllrllrrlrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) 2 5512) 3 9503) :=
  EmptyBox.join 4 17262 case28lllrllrrlrlrrl case28lllrllrrlrlrrr

theorem case28lllrllrrlrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) 2 5512) :=
  EmptyBox.join 3 9503 case28lllrllrrlrlrl case28lllrllrrlrlrr

theorem case28lllrllrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) :=
  EmptyBox.join 2 5512 case28lllrllrrlrll case28lllrllrrlrlr

theorem case28lllrllrrlrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) 3 9503) 2 12458) :=
  EmptyBox.join 1 25887 case28lllrllrrlrrrll case28lllrllrrlrrrlr

theorem case28lllrllrrlrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) 3 9503) :=
  EmptyBox.join 2 12458 case28lllrllrrlrrrl case28lllrllrrlrrrr

theorem case28lllrllrrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) 2 9503) :=
  EmptyBox.join 3 9503 case28lllrllrrlrrl case28lllrllrrlrrr

theorem case28lllrllrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 4 15062) :=
  EmptyBox.join 2 9503 case28lllrllrrlrl case28lllrllrrlrr

theorem case28lllrllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) :=
  EmptyBox.join 4 15062 case28lllrllrrll case28lllrllrrlr

theorem case28lllrllrrrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 2 9503) 4 15653) 3 9503) :=
  EmptyBox.join 1 25887 case28lllrllrrrrlrl case28lllrllrrrrlrr

theorem case28lllrllrrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 2 9503) 4 15653) :=
  EmptyBox.join 3 9503 case28lllrllrrrrll case28lllrllrrrrlr

theorem case28lllrllrrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 2 9503) 4 15653) :=
  EmptyBox.join 1 25887 case28lllrllrrrrrl case28lllrllrrrrrr

theorem case28lllrllrrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) 2 9503) :=
  EmptyBox.join 4 15653 case28lllrllrrrrl case28lllrllrrrrr

theorem case28lllrllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) 20 6202) :=
  EmptyBox.join 2 9503 case28lllrllrrrl case28lllrllrrrr

theorem case28lllrllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) 29 35098) :=
  EmptyBox.join 20 6202 case28lllrllrrl case28lllrllrrr

theorem case28lllrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 5 5212) :=
  EmptyBox.join 29 35098 case28lllrllrl case28lllrllrr

theorem case28lllrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) :=
  EmptyBox.join 5 5212 case28lllrlll case28lllrllr

theorem case28lllrlrllllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) 29 82864) 3 9503) 5 5212) 2 3073) :=
  EmptyBox.join 4 13614 case28lllrlrllllrrrl case28lllrlrllllrrrr

theorem case28lllrlrllllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) 29 82864) 3 9503) 5 5212) :=
  EmptyBox.join 2 3073 case28lllrlrllllrrl case28lllrlrllllrrr

theorem case28lllrlrllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) 29 82864) 3 9503) :=
  EmptyBox.join 5 5212 case28lllrlrllllrl case28lllrlrllllrr

theorem case28lllrlrllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) 29 82864) :=
  EmptyBox.join 3 9503 case28lllrlrlllll case28lllrlrllllr

theorem case28lllrlrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) :=
  EmptyBox.join 29 82864 case28lllrlrllll case28lllrlrlllr

theorem case28lllrlrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 4 15653) :=
  EmptyBox.join 29 82864 case28lllrlrllrl case28lllrlrllrr

theorem case28lllrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) :=
  EmptyBox.join 4 15653 case28lllrlrlll case28lllrlrllr

theorem case28lllrlrlrllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 29 82864) 4 15653) 5 5212) :=
  EmptyBox.join 1 25887 case28lllrlrlrllrl case28lllrlrlrllrr

theorem case28lllrlrlrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 29 82864) 4 15653) :=
  EmptyBox.join 5 5212 case28lllrlrlrlll case28lllrlrlrllr

theorem case28lllrlrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) 29 82864) :=
  EmptyBox.join 4 15653 case28lllrlrlrll case28lllrlrlrlr

theorem case28lllrlrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) 2 5512) :=
  EmptyBox.join 29 82864 case28lllrlrlrl case28lllrlrlrr

theorem case28lllrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) 2 9503) :=
  EmptyBox.join 2 5512 case28lllrlrll case28lllrlrlr

theorem case28lllrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 59772) :=
  EmptyBox.join 2 9503 case28lllrlrl case28lllrlrr

theorem case28lllrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) :=
  EmptyBox.join 29 59772 case28lllrll case28lllrlr

theorem case28lllrrrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) 29 76494) 2 7723) 20 6202) :=
  EmptyBox.join 4 15653 case28lllrrrlrrl case28lllrrrlrrr

theorem case28lllrrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) 29 76494) 2 7723) :=
  EmptyBox.join 20 6202 case28lllrrrlrl case28lllrrrlrr

theorem case28lllrrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) 29 76494) :=
  EmptyBox.join 2 7723 case28lllrrrll case28lllrrrlr

theorem case28lllrrr : EmptyBox (config 14 28) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) 29 48790) :=
  EmptyBox.join 29 76494 case28lllrrrl case28lllrrrr

theorem case28lllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) 5 8987) :=
  EmptyBox.join 29 48790 case28lllrrl case28lllrrr

theorem case28lllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) 4 11023) :=
  EmptyBox.join 5 8987 case28lllrl case28lllrr

theorem case28lll : EmptyBox (config 14 28) (setHi (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) 20 14060) :=
  EmptyBox.join 4 11023 case28llll case28lllr

theorem case28ll : EmptyBox (config 14 28) (setHi (setHi (seed (config 14 28)) 5 15494) 4 19005) :=
  EmptyBox.join 20 14060 case28lll case28llr

theorem case28lrlllllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) 29 36142) 2 5512) :=
  EmptyBox.join 3 8716 case28lrlllllrrl case28lrlllllrrr

theorem case28lrlllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) 29 36142) :=
  EmptyBox.join 2 5512 case28lrlllllrl case28lrlllllrr

theorem case28lrlllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) :=
  EmptyBox.join 29 36142 case28lrllllll case28lrlllllr

theorem case28lrllllrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) 3 7718) 4 23168) :=
  EmptyBox.join 5 5212 case28lrllllrrll case28lrllllrrlr

theorem case28lrllllrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) 3 7718) :=
  EmptyBox.join 4 23168 case28lrllllrrl case28lrllllrrr

theorem case28lrllllr : EmptyBox (config 14 28) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) 2 9503) :=
  EmptyBox.join 3 7718 case28lrllllrl case28lrllllrr

theorem case28lrllll : EmptyBox (config 14 28) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) 20 14060) :=
  EmptyBox.join 2 9503 case28lrlllll case28lrllllr

theorem case28lrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 4 26532) :=
  EmptyBox.join 20 14060 case28lrllll case28lrlllr

theorem case28lrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) :=
  EmptyBox.join 4 26532 case28lrlll case28lrllr

theorem case28lrlrrlrl : EmptyBox (config 14 28) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 29 32345) 4 26988) 29 44621) 4 23441) :=
  EmptyBox.join 2 7515 case28lrlrrlrll case28lrlrrlrlr

theorem case28lrlrrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 29 32345) 4 26988) 29 44621) :=
  EmptyBox.join 4 23441 case28lrlrrlrl case28lrlrrlrr

theorem case28lrlrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 29 32345) 4 26988) :=
  EmptyBox.join 29 44621 case28lrlrrll case28lrlrrlr

theorem case28lrlrr : EmptyBox (config 14 28) (setLo (setLo (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) 29 32345) :=
  EmptyBox.join 4 26988 case28lrlrrl case28lrlrrr

theorem case28lrlr : EmptyBox (config 14 28) (setLo (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 5 8987) :=
  EmptyBox.join 29 32345 case28lrlrl case28lrlrr

theorem case28lrl : EmptyBox (config 14 28) (setHi (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) :=
  EmptyBox.join 5 8987 case28lrll case28lrlr

theorem case28lrrlll : EmptyBox (config 14 28) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) 20 14060) 5 8987) :=
  EmptyBox.join 2 9263 case28lrrllll case28lrrlllr

theorem case28lrrll : EmptyBox (config 14 28) (setHi (setHi (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) 20 14060) :=
  EmptyBox.join 5 8987 case28lrrlll case28lrrllr

theorem case28lrrl : EmptyBox (config 14 28) (setHi (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) 4 26284) :=
  EmptyBox.join 20 14060 case28lrrll case28lrrlr

theorem case28lrr : EmptyBox (config 14 28) (setLo (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) 29 61573) :=
  EmptyBox.join 4 26284 case28lrrl case28lrrr

theorem case28lr : EmptyBox (config 14 28) (setLo (setHi (seed (config 14 28)) 5 15494) 4 19005) :=
  EmptyBox.join 29 61573 case28lrl case28lrr

theorem case28l : EmptyBox (config 14 28) (setHi (seed (config 14 28)) 5 15494) :=
  EmptyBox.join 4 19005 case28ll case28lr

theorem case28 : EmptyBox (config 14 28) (seed (config 14 28)) :=
  EmptyBox.join 5 15494 case28l case28r

theorem done28 : rejects (config 14 28) := EmptyBox.done case28

theorem case32lllllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) :=
  EmptyBox.join 2 21896 case32llllllll case32lllllllr

theorem case32llllllrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 24012) :=
  EmptyBox.join 2 21896 case32llllllrlrll case32llllllrlrlr

theorem case32llllllrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) :=
  EmptyBox.join 3 24012 case32llllllrlrl case32llllllrlrr

theorem case32llllllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) :=
  EmptyBox.join 29 28728 case32llllllrll case32llllllrlr

theorem case32llllllrrrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) 2 21163) :=
  EmptyBox.join 1 7546 case32llllllrrrlrl case32llllllrrrlrr

theorem case32llllllrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) 3 23265) :=
  EmptyBox.join 2 21163 case32llllllrrrll case32llllllrrrlr

theorem case32llllllrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 29 28728) :=
  EmptyBox.join 3 23265 case32llllllrrrl case32llllllrrrr

theorem case32llllllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) :=
  EmptyBox.join 29 28728 case32llllllrrl case32llllllrrr

theorem case32llllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) :=
  EmptyBox.join 4 2845 case32llllllrl case32llllllrr

theorem case32llllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) :=
  EmptyBox.join 5 6393 case32lllllll case32llllllr

theorem case32lllllrrllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) 29 28728) :=
  EmptyBox.join 5 8946 case32lllllrrllrl case32lllllrrllrr

theorem case32lllllrrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) 2 28994) :=
  EmptyBox.join 29 28728 case32lllllrrlll case32lllllrrllr

theorem case32lllllrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) 4 2845) :=
  EmptyBox.join 2 28994 case32lllllrrll case32lllllrrlr

theorem case32lllllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) 5 6393) :=
  EmptyBox.join 4 2845 case32lllllrrl case32lllllrrr

theorem case32lllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) 2 25887) :=
  EmptyBox.join 5 6393 case32lllllrl case32lllllrr

theorem case32lllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 6774) :=
  EmptyBox.join 2 25887 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 6774 case32lllll case32llllr

theorem case32lllrllrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 29 37154) :=
  EmptyBox.join 3 23265 case32lllrllrlrl case32lllrllrlrr

theorem case32lllrllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) :=
  EmptyBox.join 29 37154 case32lllrllrll case32lllrllrlr

theorem case32lllrllrrlll : EmptyBox (config 14 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 5 15653) :=
  EmptyBox.join 29 40253 case32lllrllrrllll case32lllrllrrlllr

theorem case32lllrllrrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) :=
  EmptyBox.join 5 15653 case32lllrllrrlll case32lllrllrrllr

theorem case32lllrllrrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) 29 37154) :=
  EmptyBox.join 5 15653 case32lllrllrrlrll case32lllrllrrlrlr

theorem case32lllrllrrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) 3 23996) :=
  EmptyBox.join 29 37154 case32lllrllrrlrl case32lllrllrrlrr

theorem case32lllrllrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) :=
  EmptyBox.join 3 23996 case32lllrllrrll case32lllrllrrlr

theorem case32lllrllrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) 2 28363) :=
  EmptyBox.join 5 14844 case32lllrllrrrl case32lllrllrrrr

theorem case32lllrllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 2 23903) :=
  EmptyBox.join 2 28363 case32lllrllrrl case32lllrllrrr

theorem case32lllrllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) :=
  EmptyBox.join 2 23903 case32lllrllrl case32lllrllrr

theorem case32lllrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) :=
  EmptyBox.join 29 28728 case32lllrlll case32lllrllr

theorem case32lllrlrrrlrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) 2 21780) 3 23265) 20 14060) :=
  EmptyBox.join 29 42896 case32lllrlrrrlrlll case32lllrlrrrlrllr

theorem case32lllrlrrrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) 2 21780) 3 23265) :=
  EmptyBox.join 20 14060 case32lllrlrrrlrll case32lllrlrrrlrlr

theorem case32lllrlrrrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) 2 21780) :=
  EmptyBox.join 3 23265 case32lllrlrrrlrl case32lllrlrrrlrr

theorem case32lllrlrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) :=
  EmptyBox.join 2 21780 case32lllrlrrrll case32lllrlrrrlr

theorem case32lllrlrrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) 3 23265) :=
  EmptyBox.join 5 15653 case32lllrlrrrrll case32lllrlrrrrlr

theorem case32lllrlrrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) 2 25688) :=
  EmptyBox.join 3 23265 case32lllrlrrrrl case32lllrlrrrrr

theorem case32lllrlrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) 29 38628) :=
  EmptyBox.join 2 25688 case32lllrlrrrl case32lllrlrrrr

theorem case32lllrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) 29 28728) :=
  EmptyBox.join 29 38628 case32lllrlrrl case32lllrlrrr

theorem case32lllrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) 4 4206) :=
  EmptyBox.join 29 28728 case32lllrlrl case32lllrlrr

theorem case32lllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 7623) :=
  EmptyBox.join 4 4206 case32lllrll case32lllrlr

theorem case32lllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 7623 case32lllrl case32lllrr

theorem case32lll : EmptyBox (config 14 32) (setHi (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) :=
  EmptyBox.join 5 11023 case32llll case32lllr

theorem case32llrlllllrrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 24678) 5 3708) 2 28076) 4 2335) 29 60426) :=
  EmptyBox.join 1 9229 case32llrlllllrrrrll case32llrlllllrrrrlr

theorem case32llrlllllrrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 24678) 5 3708) 2 28076) 4 2335) :=
  EmptyBox.join 29 60426 case32llrlllllrrrrl case32llrlllllrrrrr

theorem case32llrlllllrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 24678) 5 3708) 2 28076) :=
  EmptyBox.join 4 2335 case32llrlllllrrrl case32llrlllllrrrr

theorem case32llrlllllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 24678) 5 3708) :=
  EmptyBox.join 2 28076 case32llrlllllrrl case32llrlllllrrr

theorem case32llrlllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 24678) :=
  EmptyBox.join 5 3708 case32llrlllllrl case32llrlllllrr

theorem case32llrlllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) :=
  EmptyBox.join 2 24678 case32llrllllll case32llrlllllr

theorem case32llrllllrrrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 23265) 2 27256) 3 23265) 5 8486) :=
  EmptyBox.join 2 29571 case32llrllllrrrlll case32llrllllrrrllr

theorem case32llrllllrrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 23265) 2 27256) 3 23265) :=
  EmptyBox.join 5 8486 case32llrllllrrrll case32llrllllrrrlr

theorem case32llrllllrrr : EmptyBox (config 14 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 23265) 2 27256) :=
  EmptyBox.join 3 23265 case32llrllllrrrl case32llrllllrrrr

theorem case32llrllllrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) 2 23265) :=
  EmptyBox.join 2 27256 case32llrllllrrl case32llrllllrrr

theorem case32llrllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 5 6393) :=
  EmptyBox.join 2 23265 case32llrllllrl case32llrllllrr

theorem case32llrllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) :=
  EmptyBox.join 5 6393 case32llrlllll case32llrllllr

theorem case32llrlllrlrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 29 60426) 2 25887) 5 6393) :=
  EmptyBox.join 2 28777 case32llrlllrlrrl case32llrlllrlrrr

theorem case32llrlllrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 29 60426) 2 25887) :=
  EmptyBox.join 5 6393 case32llrlllrlrl case32llrlllrlrr

theorem case32llrlllrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) 29 60426) :=
  EmptyBox.join 2 25887 case32llrlllrll case32llrlllrlr

theorem case32llrlllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) 4 4254) :=
  EmptyBox.join 29 60426 case32llrlllrl case32llrlllrr

theorem case32llrlll : EmptyBox (config 14 32) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) 29 76494) :=
  EmptyBox.join 4 4254 case32llrllll case32llrlllr

theorem case32llrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 8772) :=
  EmptyBox.join 29 76494 case32llrlll case32llrllr

theorem case32llrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 8772 case32llrll case32llrlr

theorem case32llrrllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 9354) 29 76494) 2 25887) :=
  EmptyBox.join 4 4747 case32llrrllrl case32llrrllrr

theorem case32llrrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 9354) 29 76494) :=
  EmptyBox.join 2 25887 case32llrrlll case32llrrllr

theorem case32llrrl : EmptyBox (config 14 32) (setHi (setLo (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) 4 9354) :=
  EmptyBox.join 29 76494 case32llrrll case32llrrlr

theorem case32llrr : EmptyBox (config 14 32) (setLo (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 9354 case32llrrl case32llrrr

theorem case32llr : EmptyBox (config 14 32) (setLo (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) :=
  EmptyBox.join 5 11023 case32llrl case32llrr

theorem case32ll : EmptyBox (config 14 32) (setHi (setHi (seed (config 14 32)) 4 16128) 5 19005) :=
  EmptyBox.join 29 48790 case32lll case32llr

theorem case32lrlrllllr : EmptyBox (config 14 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) 4 6774) 5 25164) 29 37154) 4 3412) 2 23339) :=
  EmptyBox.join 2 27299 case32lrlrllllrl case32lrlrllllrr

theorem case32lrlrllll : EmptyBox (config 14 32) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) 4 6774) 5 25164) 29 37154) 4 3412) :=
  EmptyBox.join 2 23339 case32lrlrlllll case32lrlrllllr

theorem case32lrlrlll : EmptyBox (config 14 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) 4 6774) 5 25164) 29 37154) :=
  EmptyBox.join 4 3412 case32lrlrllll case32lrlrlllr

theorem case32lrlrll : EmptyBox (config 14 32) (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) 4 6774) 5 25164) :=
  EmptyBox.join 29 37154 case32lrlrlll case32lrlrllr

theorem case32lrlrl : EmptyBox (config 14 32) (setHi (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) 4 6774) :=
  EmptyBox.join 5 25164 case32lrlrll case32lrlrlr

theorem case32lrlr : EmptyBox (config 14 32) (setLo (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) 29 28728) :=
  EmptyBox.join 4 6774 case32lrlrl case32lrlrr

theorem case32lrl : EmptyBox (config 14 32) (setHi (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) 29 48790) :=
  EmptyBox.join 29 28728 case32lrll case32lrlr

theorem case32lr : EmptyBox (config 14 32) (setLo (setHi (seed (config 14 32)) 4 16128) 5 19005) :=
  EmptyBox.join 29 48790 case32lrl case32lrr

theorem case32l : EmptyBox (config 14 32) (setHi (seed (config 14 32)) 4 16128) :=
  EmptyBox.join 5 19005 case32ll case32lr

theorem case32 : EmptyBox (config 14 32) (seed (config 14 32)) :=
  EmptyBox.join 4 16128 case32l case32r

theorem done32 : rejects (config 14 32) := EmptyBox.done case32

theorem case40llllllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 25887) 5 3443) :=
  EmptyBox.join 28 58641 case40llllllllrl case40llllllllrr

theorem case40llllllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 25887) :=
  EmptyBox.join 5 3443 case40lllllllll case40llllllllr

theorem case40lllllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) :=
  EmptyBox.join 2 25887 case40llllllll case40lllllllr

theorem case40llllllrllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 23265) 20 14060) 2 19274) 1 7971) :=
  EmptyBox.join 2 20950 case40llllllrllrrl case40llllllrllrrr

theorem case40llllllrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 23265) 20 14060) 2 19274) :=
  EmptyBox.join 1 7971 case40llllllrllrl case40llllllrllrr

theorem case40llllllrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 23265) 20 14060) :=
  EmptyBox.join 2 19274 case40llllllrlll case40llllllrllr

theorem case40llllllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) 2 23265) :=
  EmptyBox.join 20 14060 case40llllllrll case40llllllrlr

theorem case40llllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 4067) :=
  EmptyBox.join 2 23265 case40llllllrl case40llllllrr

theorem case40llllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) :=
  EmptyBox.join 4 4067 case40lllllll case40llllllr

theorem case40lllllrllrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 2 19751) 4 3258) 29 31226) :=
  EmptyBox.join 1 8867 case40lllllrllrrrl case40lllllrllrrrr

theorem case40lllllrllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 2 19751) 4 3258) :=
  EmptyBox.join 29 31226 case40lllllrllrrl case40lllllrllrrr

theorem case40lllllrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 2 19751) :=
  EmptyBox.join 4 3258 case40lllllrllrl case40lllllrllrr

theorem case40lllllrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) :=
  EmptyBox.join 2 19751 case40lllllrlll case40lllllrllr

theorem case40lllllrlrrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 3 9503) 4 3258) 2 27256) :=
  EmptyBox.join 1 8035 case40lllllrlrrrll case40lllllrlrrrlr

theorem case40lllllrlrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 3 9503) 4 3258) :=
  EmptyBox.join 2 27256 case40lllllrlrrrl case40lllllrlrrrr

theorem case40lllllrlrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) 3 9503) :=
  EmptyBox.join 4 3258 case40lllllrlrrl case40lllllrlrrr

theorem case40lllllrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 2 23265) :=
  EmptyBox.join 3 9503 case40lllllrlrl case40lllllrlrr

theorem case40lllllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) :=
  EmptyBox.join 2 23265 case40lllllrll case40lllllrlr

theorem case40lllllrrrlrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 29 31226) 2 24639) 2 20723) 20 14060) 20 6202) :=
  EmptyBox.join 1 9204 case40lllllrrrlrlll case40lllllrrrlrllr

theorem case40lllllrrrlrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 29 31226) 2 24639) 2 20723) 20 14060) :=
  EmptyBox.join 20 6202 case40lllllrrrlrll case40lllllrrrlrlr

theorem case40lllllrrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 29 31226) 2 24639) 2 20723) :=
  EmptyBox.join 20 14060 case40lllllrrrlrl case40lllllrrrlrr

theorem case40lllllrrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 29 31226) 2 24639) :=
  EmptyBox.join 2 20723 case40lllllrrrll case40lllllrrrlr

theorem case40lllllrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) 29 31226) :=
  EmptyBox.join 2 24639 case40lllllrrrl case40lllllrrrr

theorem case40lllllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) 4 5617) :=
  EmptyBox.join 29 31226 case40lllllrrl case40lllllrrr

theorem case40lllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 5 5936) :=
  EmptyBox.join 4 5617 case40lllllrl case40lllllrr

theorem case40lllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) :=
  EmptyBox.join 5 5936 case40llllll case40lllllr

theorem case40llllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) 2 23265) :=
  EmptyBox.join 4 5617 case40llllrrl case40llllrrr

theorem case40llllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) 5 11023) :=
  EmptyBox.join 2 23265 case40llllrl case40llllrr

theorem case40llll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) :=
  EmptyBox.join 5 11023 case40lllll case40llllr

theorem case40lllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9684) :=
  EmptyBox.join 5 11023 case40lllrl case40lllrr

theorem case40lll : EmptyBox (config 14 40) (setHi (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) :=
  EmptyBox.join 4 9684 case40llll case40lllr

theorem case40llrllllllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) 4 5657) 5 6393) 2 19274) :=
  EmptyBox.join 1 6881 case40llrllllllllrl case40llrllllllllrr

theorem case40llrllllllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) 4 5657) 5 6393) :=
  EmptyBox.join 2 19274 case40llrlllllllll case40llrllllllllr

theorem case40llrlllllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) 4 5657) :=
  EmptyBox.join 5 6393 case40llrllllllll case40llrlllllllr

theorem case40llrllllllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) 4 5657) 5 6393) :=
  EmptyBox.join 2 19274 case40llrllllllrll case40llrllllllrlr

theorem case40llrllllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) 4 5657) :=
  EmptyBox.join 5 6393 case40llrllllllrl case40llrllllllrr

theorem case40llrllllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) 20 6202) :=
  EmptyBox.join 4 5657 case40llrlllllll case40llrllllllr

theorem case40llrlllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 20 14060) :=
  EmptyBox.join 20 6202 case40llrllllll case40llrlllllr

theorem case40llrllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) :=
  EmptyBox.join 20 14060 case40llrlllll case40llrllllr

theorem case40llrlllrlllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 5 3579) :=
  EmptyBox.join 2 27256 case40llrlllrlllrl case40llrlllrlllrr

theorem case40llrlllrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) :=
  EmptyBox.join 5 3579 case40llrlllrllll case40llrlllrlllr

theorem case40llrlllrllrlllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) 2 27256) 5 3708) 20 6202) :=
  EmptyBox.join 29 63973 case40llrlllrllrlllrll case40llrlllrllrlllrlr

theorem case40llrlllrllrlllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) 2 27256) 5 3708) :=
  EmptyBox.join 20 6202 case40llrlllrllrlllrl case40llrlllrllrlllrr

theorem case40llrlllrllrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) 2 27256) :=
  EmptyBox.join 5 3708 case40llrlllrllrllll case40llrlllrllrlllr

theorem case40llrlllrllrllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) 2 27256) 20 6202) :=
  EmptyBox.join 5 3708 case40llrlllrllrllrll case40llrlllrllrllrlr

theorem case40llrlllrllrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) 2 27256) :=
  EmptyBox.join 20 6202 case40llrlllrllrllrl case40llrlllrllrllrr

theorem case40llrlllrllrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 20 14060) :=
  EmptyBox.join 2 27256 case40llrlllrllrlll case40llrlllrllrllr

theorem case40llrlllrllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) :=
  EmptyBox.join 20 14060 case40llrlllrllrll case40llrlllrllrlr

theorem case40llrlllrllrrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 29 64927) 2 27256) 5 3708) :=
  EmptyBox.join 2 24941 case40llrlllrllrrllrl case40llrlllrllrrllrr

theorem case40llrlllrllrrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 29 64927) 2 27256) :=
  EmptyBox.join 5 3708 case40llrlllrllrrlll case40llrlllrllrrllr

theorem case40llrlllrllrrlrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 29 64927) 2 27256) 5 3708) :=
  EmptyBox.join 2 29571 case40llrlllrllrrlrrl case40llrlllrllrrlrrr

theorem case40llrlllrllrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 29 64927) 2 27256) :=
  EmptyBox.join 5 3708 case40llrlllrllrrlrl case40llrlllrllrrlrr

theorem case40llrlllrllrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) 29 64927) :=
  EmptyBox.join 2 27256 case40llrlllrllrrll case40llrlllrllrrlr

theorem case40llrlllrllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) 1 9409) :=
  EmptyBox.join 29 64927 case40llrlllrllrrl case40llrlllrllrrr

theorem case40llrlllrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 4 3281) :=
  EmptyBox.join 1 9409 case40llrlllrllrl case40llrlllrllrr

theorem case40llrlllrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) :=
  EmptyBox.join 4 3281 case40llrlllrlll case40llrlllrllr

theorem case40llrlllrlrlllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) 1 7366) 20 14060) 4 3281) :=
  EmptyBox.join 29 63973 case40llrlllrlrlllrl case40llrlllrlrlllrr

theorem case40llrlllrlrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) 1 7366) 20 14060) :=
  EmptyBox.join 4 3281 case40llrlllrlrllll case40llrlllrlrlllr

theorem case40llrlllrlrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) 1 7366) :=
  EmptyBox.join 20 14060 case40llrlllrlrlll case40llrlllrlrllr

theorem case40llrlllrlrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) :=
  EmptyBox.join 1 7366 case40llrlllrlrll case40llrlllrlrlr

theorem case40llrlllrlrrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) 29 63973) 4 3281) :=
  EmptyBox.join 1 9124 case40llrlllrlrrlrl case40llrlllrlrrlrr

theorem case40llrlllrlrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) 29 63973) :=
  EmptyBox.join 4 3281 case40llrlllrlrrll case40llrlllrlrrlr

theorem case40llrlllrlrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) 2 27256) :=
  EmptyBox.join 29 63973 case40llrlllrlrrl case40llrlllrlrrr

theorem case40llrlllrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 5 6393) :=
  EmptyBox.join 2 27256 case40llrlllrlrl case40llrlllrlrr

theorem case40llrlllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) :=
  EmptyBox.join 5 6393 case40llrlllrll case40llrlllrlr

theorem case40llrlllrrllllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 29 65520) 3 9503) :=
  EmptyBox.join 1 8890 case40llrlllrrllllrl case40llrlllrrllllrr

theorem case40llrlllrrllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 29 65520) :=
  EmptyBox.join 3 9503 case40llrlllrrlllll case40llrlllrrllllr

theorem case40llrlllrrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) :=
  EmptyBox.join 29 65520 case40llrlllrrllll case40llrlllrrlllr

theorem case40llrlllrrllrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 1 7979) :=
  EmptyBox.join 1 12179 case40llrlllrrllrlrl case40llrlllrrllrlrr

theorem case40llrlllrrllrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) :=
  EmptyBox.join 1 7979 case40llrlllrrllrll case40llrlllrrllrlr

theorem case40llrlllrrllrrrllll : EmptyBox (config 14 40) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) 4 8033) 5 9078) 2 29571) :=
  EmptyBox.join 1 7186 case40llrlllrrllrrrlllll case40llrlllrrllrrrllllr

theorem case40llrlllrrllrrrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) 4 8033) 5 9078) :=
  EmptyBox.join 2 29571 case40llrlllrrllrrrllll case40llrlllrrllrrrlllr

theorem case40llrlllrrllrrrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) 4 8033) :=
  EmptyBox.join 5 9078 case40llrlllrrllrrrlll case40llrlllrrllrrrllr

theorem case40llrlllrrllrrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) 29 65520) :=
  EmptyBox.join 4 8033 case40llrlllrrllrrrll case40llrlllrrllrrrlr

theorem case40llrlllrrllrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) 3 9503) :=
  EmptyBox.join 29 65520 case40llrlllrrllrrrl case40llrlllrrllrrrr

theorem case40llrlllrrllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) 2 27256) :=
  EmptyBox.join 3 9503 case40llrlllrrllrrl case40llrlllrrllrrr

theorem case40llrlllrrllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) 5 6393) :=
  EmptyBox.join 2 27256 case40llrlllrrllrl case40llrlllrrllrr

theorem case40llrlllrrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) 20 6202) :=
  EmptyBox.join 5 6393 case40llrlllrrlll case40llrlllrrllr

theorem case40llrlllrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) 20 14060) :=
  EmptyBox.join 20 6202 case40llrlllrrll case40llrlllrrlr

theorem case40llrlllrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) 4 5657) :=
  EmptyBox.join 20 14060 case40llrlllrrl case40llrlllrrr

theorem case40llrlllr : EmptyBox (config 14 40) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 2 23265) :=
  EmptyBox.join 4 5657 case40llrlllrl case40llrlllrr

theorem case40llrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) :=
  EmptyBox.join 2 23265 case40llrllll case40llrlllr

theorem case40llrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) :=
  EmptyBox.join 29 78992 case40llrlll case40llrllr

theorem case40llrlrlrrr : EmptyBox (config 14 40) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) 3 9503) :=
  EmptyBox.join 2 27256 case40llrlrlrrrl case40llrlrlrrrr

theorem case40llrlrlrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) 2 23265) :=
  EmptyBox.join 3 9503 case40llrlrlrrl case40llrlrlrrr

theorem case40llrlrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) 4 5657) :=
  EmptyBox.join 2 23265 case40llrlrlrl case40llrlrlrr

theorem case40llrlrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) 29 78992) :=
  EmptyBox.join 4 5657 case40llrlrll case40llrlrlr

theorem case40llrlr : EmptyBox (config 14 40) (setLo (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 5 11023) :=
  EmptyBox.join 29 78992 case40llrlrl case40llrlrr

theorem case40llrl : EmptyBox (config 14 40) (setHi (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) :=
  EmptyBox.join 5 11023 case40llrll case40llrlr

theorem case40llrrlll : EmptyBox (config 14 40) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) 20 14060) :=
  EmptyBox.join 2 23265 case40llrrllll case40llrrlllr

theorem case40llrrll : EmptyBox (config 14 40) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) 5 11023) :=
  EmptyBox.join 20 14060 case40llrrlll case40llrrllr

theorem case40llrrl : EmptyBox (config 14 40) (setHi (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) 29 78992) :=
  EmptyBox.join 5 11023 case40llrrll case40llrrlr

theorem case40llrr : EmptyBox (config 14 40) (setLo (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) 4 9754) :=
  EmptyBox.join 29 78992 case40llrrl case40llrrr

theorem case40llr : EmptyBox (config 14 40) (setLo (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) 29 53097) :=
  EmptyBox.join 4 9754 case40llrl case40llrr

theorem case40ll : EmptyBox (config 14 40) (setHi (setHi (seed (config 14 40)) 4 16817) 5 19005) :=
  EmptyBox.join 29 53097 case40lll case40llr

theorem case40l : EmptyBox (config 14 40) (setHi (seed (config 14 40)) 4 16817) :=
  EmptyBox.join 5 19005 case40ll case40lr

theorem case40 : EmptyBox (config 14 40) (seed (config 14 40)) :=
  EmptyBox.join 4 16817 case40l case40r

theorem done40 : rejects (config 14 40) := EmptyBox.done case40

theorem case48llll : EmptyBox (config 14 48) (setHi (setHi (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) 4 10530) :=
  EmptyBox.join 2 6881 case48lllll case48llllr

theorem case48lll : EmptyBox (config 14 48) (setHi (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) 29 48790) :=
  EmptyBox.join 4 10530 case48llll case48lllr

theorem case48ll : EmptyBox (config 14 48) (setHi (setHi (seed (config 14 48)) 4 19005) 5 17525) :=
  EmptyBox.join 29 48790 case48lll case48llr

theorem case48l : EmptyBox (config 14 48) (setHi (seed (config 14 48)) 4 19005) :=
  EmptyBox.join 5 17525 case48ll case48lr

theorem case48 : EmptyBox (config 14 48) (seed (config 14 48)) :=
  EmptyBox.join 4 19005 case48l case48r

theorem done48 : rejects (config 14 48) := EmptyBox.done case48

theorem case52ll : EmptyBox (config 14 52) (setHi (setHi (seed (config 14 52)) 4 19005) 5 17514) :=
  EmptyBox.join 29 48790 case52lll case52llr

theorem case52l : EmptyBox (config 14 52) (setHi (seed (config 14 52)) 4 19005) :=
  EmptyBox.join 5 17514 case52ll case52lr

theorem case52 : EmptyBox (config 14 52) (seed (config 14 52)) :=
  EmptyBox.join 4 19005 case52l case52r

theorem done52 : rejects (config 14 52) := EmptyBox.done case52

theorem case56lllllrll : EmptyBox (config 14 56) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) 5 6498) :=
  EmptyBox.join 4 6393 case56lllllrlll case56lllllrllr

theorem case56lllllrl : EmptyBox (config 14 56) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) 4 11023) :=
  EmptyBox.join 5 6498 case56lllllrll case56lllllrlr

theorem case56lllllr : EmptyBox (config 14 56) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) 2 6881) :=
  EmptyBox.join 4 11023 case56lllllrl case56lllllrr

theorem case56lllll : EmptyBox (config 14 56) (setHi (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) 29 48962) :=
  EmptyBox.join 2 6881 case56llllll case56lllllr

theorem case56llll : EmptyBox (config 14 56) (setHi (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) 20 6202) :=
  EmptyBox.join 29 48962 case56lllll case56llllr

theorem case56lll : EmptyBox (config 14 56) (setHi (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) 20 14060) :=
  EmptyBox.join 20 6202 case56llll case56lllr

theorem case56ll : EmptyBox (config 14 56) (setHi (setHi (seed (config 14 56)) 5 15472) 4 19005) :=
  EmptyBox.join 20 14060 case56lll case56llr

theorem case56l : EmptyBox (config 14 56) (setHi (seed (config 14 56)) 5 15472) :=
  EmptyBox.join 4 19005 case56ll case56lr

theorem case56 : EmptyBox (config 14 56) (seed (config 14 56)) :=
  EmptyBox.join 5 15472 case56l case56r

theorem done56 : rejects (config 14 56) := EmptyBox.done case56

theorem case60lllllll : EmptyBox (config 14 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) 5 6499) :=
  EmptyBox.join 4 6393 case60llllllll case60lllllllr

theorem case60llllll : EmptyBox (config 14 60) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) 4 11023) :=
  EmptyBox.join 5 6499 case60lllllll case60llllllr

theorem case60lllll : EmptyBox (config 14 60) (setHi (setHi (setHi (setHi (setHi (seed (config 14 60)) 5 15473) 4 19005) 20 14060) 20 6202) 29 53771) :=
  EmptyBox.join 4 11023 case60llllll case60lllllr
