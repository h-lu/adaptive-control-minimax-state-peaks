module

public import PeakReview.Proofs.Atlas.R22.Tests0000
public import PeakReview.Proofs.Atlas.R22.Tests0001
public import PeakReview.Proofs.Atlas.R22.Tests0002
public import PeakReview.Proofs.Atlas.R22.Tests0003
public import PeakReview.Proofs.Atlas.R22.Tests0004
public import PeakReview.Proofs.Atlas.R22.Tests0005
public import PeakReview.Proofs.Atlas.R22.Tests0006
public import PeakReview.Proofs.Atlas.R22.Tests0007
public import PeakReview.Proofs.Atlas.R22.Tests0008
public import PeakReview.Proofs.Atlas.R22.Tests0009
public import PeakReview.Proofs.Atlas.R22.Tests0010
public import PeakReview.Proofs.Atlas.R22.Tests0011

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllrl : EmptyBox (config 22 0) (setHi (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) :=
  EmptyBox.join 5 6393 case00lllrll case00lllrlr

theorem case00lllrrll : EmptyBox (config 22 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) 5 15516) :=
  EmptyBox.join 3 23265 case00lllrrlll case00lllrrllr

theorem case00lllrrl : EmptyBox (config 22 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) 4 5780) :=
  EmptyBox.join 5 15516 case00lllrrll case00lllrrlr

theorem case00lllrr : EmptyBox (config 22 0) (setLo (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) 5 11023) :=
  EmptyBox.join 4 5780 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 22 0) (setLo (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 2 25887) :=
  EmptyBox.join 5 11023 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 22 0) (setHi (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 2 25887 case00llll case00lllr

theorem case00llrrll : EmptyBox (config 22 0) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) :=
  EmptyBox.join 5 26988 case00llrrlll case00llrrllr

theorem case00llrrlrl : EmptyBox (config 22 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) 5 26988) :=
  EmptyBox.join 4 3215 case00llrrlrll case00llrrlrlr

theorem case00llrrlr : EmptyBox (config 22 0) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) 29 32722) :=
  EmptyBox.join 5 26988 case00llrrlrl case00llrrlrr

theorem case00llrrl : EmptyBox (config 22 0) (setHi (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) 4 7110) :=
  EmptyBox.join 29 32722 case00llrrll case00llrrlr

theorem case00llrr : EmptyBox (config 22 0) (setLo (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 29 21086) :=
  EmptyBox.join 4 7110 case00llrrl case00llrrr

theorem case00llr : EmptyBox (config 22 0) (setLo (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 29 21086 case00llrl case00llrr

theorem case00ll : EmptyBox (config 22 0) (setHi (setHi (seed (config 22 0)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case00lll case00llr

theorem case00lrlll : EmptyBox (config 22 0) (setHi (setHi (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) 4 7790) :=
  EmptyBox.join 5 6393 case00lrllll case00lrlllr

theorem case00lrll : EmptyBox (config 22 0) (setHi (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) 5 11023) :=
  EmptyBox.join 4 7790 case00lrlll case00lrllr

theorem case00lrl : EmptyBox (config 22 0) (setHi (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 5 11023 case00lrll case00lrlr

theorem case00lr : EmptyBox (config 22 0) (setLo (setHi (seed (config 22 0)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case00lrl case00lrr

theorem case00l : EmptyBox (config 22 0) (setHi (seed (config 22 0)) 4 13763) :=
  EmptyBox.join 29 48790 case00ll case00lr

theorem case00 : EmptyBox (config 22 0) (seed (config 22 0)) :=
  EmptyBox.join 4 13763 case00l case00r

theorem done00 : rejects (config 22 0) := EmptyBox.done case00

theorem case04llll : EmptyBox (config 22 4) (setHi (setHi (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 5 11023) :=
  EmptyBox.join 2 25887 case04lllll case04llllr

theorem case04lll : EmptyBox (config 22 4) (setHi (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 5 11023 case04llll case04lllr

theorem case04llrr : EmptyBox (config 22 4) (setLo (setLo (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) 29 21088) :=
  EmptyBox.join 4 5780 case04llrrl case04llrrr

theorem case04llr : EmptyBox (config 22 4) (setLo (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 29 21088 case04llrl case04llrr

theorem case04ll : EmptyBox (config 22 4) (setHi (setHi (seed (config 22 4)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case04lll case04llr

theorem case04l : EmptyBox (config 22 4) (setHi (seed (config 22 4)) 4 13763) :=
  EmptyBox.join 29 48790 case04ll case04lr

theorem case04 : EmptyBox (config 22 4) (seed (config 22 4)) :=
  EmptyBox.join 4 13763 case04l case04r

theorem done04 : rejects (config 22 4) := EmptyBox.done case04

theorem case08lll : EmptyBox (config 22 8) (setHi (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 8085 case08llll case08lllr

theorem case08llrlllllll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) 29 76494) :=
  EmptyBox.join 4 3371 case08llrllllllll case08llrlllllllr

theorem case08llrllllll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) 5 6393) :=
  EmptyBox.join 29 76494 case08llrlllllll case08llrllllllr

theorem case08llrlllll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) 4 6393) :=
  EmptyBox.join 5 6393 case08llrllllll case08llrlllllr

theorem case08llrllll : EmptyBox (config 22 8) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) 20 6202) :=
  EmptyBox.join 4 6393 case08llrlllll case08llrllllr

theorem case08llrlll : EmptyBox (config 22 8) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 20 14060) :=
  EmptyBox.join 20 6202 case08llrllll case08llrlllr

theorem case08llrll : EmptyBox (config 22 8) (setHi (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) :=
  EmptyBox.join 20 14060 case08llrlll case08llrllr

theorem case08llrl : EmptyBox (config 22 8) (setHi (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 5 11023 case08llrll case08llrlr

theorem case08llr : EmptyBox (config 22 8) (setLo (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 11023 case08llrl case08llrr

theorem case08ll : EmptyBox (config 22 8) (setHi (setHi (seed (config 22 8)) 4 19005) 5 19005) :=
  EmptyBox.join 29 48790 case08lll case08llr

theorem case08l : EmptyBox (config 22 8) (setHi (seed (config 22 8)) 4 19005) :=
  EmptyBox.join 5 19005 case08ll case08lr

theorem case08 : EmptyBox (config 22 8) (seed (config 22 8)) :=
  EmptyBox.join 4 19005 case08l case08r

theorem done08 : rejects (config 22 8) := EmptyBox.done case08

theorem case12llllllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) 2 21896) :=
  EmptyBox.join 4 3387 case12lllllllll case12llllllllr

theorem case12lllllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) 5 6393) :=
  EmptyBox.join 2 21896 case12llllllll case12lllllllr

theorem case12llllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) 2 25887) :=
  EmptyBox.join 5 6393 case12lllllll case12llllllr

theorem case12lllll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) 5 11023) :=
  EmptyBox.join 2 25887 case12llllll case12lllllr

theorem case12llll : EmptyBox (config 22 12) (setHi (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 8064) :=
  EmptyBox.join 5 11023 case12lllll case12llllr

theorem case12lll : EmptyBox (config 22 12) (setHi (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 8064 case12llll case12lllr

theorem case12llrlll : EmptyBox (config 22 12) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) 29 76494) :=
  EmptyBox.join 4 6393 case12llrllll case12llrlllr

theorem case12llrll : EmptyBox (config 22 12) (setHi (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 5 11023) :=
  EmptyBox.join 29 76494 case12llrlll case12llrllr

theorem case12llrl : EmptyBox (config 22 12) (setHi (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 5 11023 case12llrll case12llrlr

theorem case12llrrl : EmptyBox (config 22 12) (setHi (setLo (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) 29 76494) :=
  EmptyBox.join 5 11023 case12llrrll case12llrrlr

theorem case12llrr : EmptyBox (config 22 12) (setLo (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) 4 11023) :=
  EmptyBox.join 29 76494 case12llrrl case12llrrr

theorem case12llr : EmptyBox (config 22 12) (setLo (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 11023 case12llrl case12llrr

theorem case12ll : EmptyBox (config 22 12) (setHi (setHi (seed (config 22 12)) 4 19005) 5 19005) :=
  EmptyBox.join 29 48790 case12lll case12llr

theorem case12l : EmptyBox (config 22 12) (setHi (seed (config 22 12)) 4 19005) :=
  EmptyBox.join 5 19005 case12ll case12lr

theorem case12 : EmptyBox (config 22 12) (seed (config 22 12)) :=
  EmptyBox.join 4 19005 case12l case12r

theorem done12 : rejects (config 22 12) := EmptyBox.done case12

theorem case20llllllr : EmptyBox (config 22 20) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) 2 6881) :=
  EmptyBox.join 2 10872 case20llllllrl case20llllllrr

theorem case20llllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) 4 6393) :=
  EmptyBox.join 2 6881 case20lllllll case20llllllr

theorem case20lllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 5780) :=
  EmptyBox.join 4 6393 case20llllll case20lllllr

theorem case20llll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) :=
  EmptyBox.join 5 5780 case20lllll case20llllr

theorem case20lll : EmptyBox (config 22 20) (setHi (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) :=
  EmptyBox.join 4 11023 case20llll case20lllr

theorem case20ll : EmptyBox (config 22 20) (setHi (setHi (seed (config 22 20)) 4 19005) 29 48790) :=
  EmptyBox.join 5 13763 case20lll case20llr

theorem case20lrllllllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) 2 9503) :=
  EmptyBox.join 4 3708 case20lrlllllllll case20lrllllllllr

theorem case20lrlllllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) 5 4630) :=
  EmptyBox.join 2 9503 case20lrllllllll case20lrlllllllr

theorem case20lrllllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) 20 6202) :=
  EmptyBox.join 5 4630 case20lrlllllll case20lrllllllr

theorem case20lrlllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) 4 6393) :=
  EmptyBox.join 20 6202 case20lrllllll case20lrlllllr

theorem case20lrllll : EmptyBox (config 22 20) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) 20 14060) :=
  EmptyBox.join 4 6393 case20lrlllll case20lrllllr

theorem case20lrlll : EmptyBox (config 22 20) (setHi (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) 5 7983) :=
  EmptyBox.join 20 14060 case20lrllll case20lrlllr

theorem case20lrll : EmptyBox (config 22 20) (setHi (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) 4 11023) :=
  EmptyBox.join 5 7983 case20lrlll case20lrllr

theorem case20lrl : EmptyBox (config 22 20) (setHi (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) 5 13763) :=
  EmptyBox.join 4 11023 case20lrll case20lrlr

theorem case20lr : EmptyBox (config 22 20) (setLo (setHi (seed (config 22 20)) 4 19005) 29 48790) :=
  EmptyBox.join 5 13763 case20lrl case20lrr

theorem case20l : EmptyBox (config 22 20) (setHi (seed (config 22 20)) 4 19005) :=
  EmptyBox.join 29 48790 case20ll case20lr

theorem case20 : EmptyBox (config 22 20) (seed (config 22 20)) :=
  EmptyBox.join 4 19005 case20l case20r

theorem done20 : rejects (config 22 20) := EmptyBox.done case20

theorem case28lllllllrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) 2 10872) 4 3708) :=
  EmptyBox.join 5 2685 case28lllllllrllrrl case28lllllllrllrrr

theorem case28lllllllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) 2 10872) :=
  EmptyBox.join 4 3708 case28lllllllrllrl case28lllllllrllrr

theorem case28lllllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) :=
  EmptyBox.join 2 10872 case28lllllllrlll case28lllllllrllr

theorem case28lllllllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 4630) :=
  EmptyBox.join 4 3708 case28lllllllrlrl case28lllllllrlrr

theorem case28lllllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) :=
  EmptyBox.join 5 4630 case28lllllllrll case28lllllllrlr

theorem case28lllllllrrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 2563) 3 9503) :=
  EmptyBox.join 4 9078 case28lllllllrrllrrl case28lllllllrrllrrr

theorem case28lllllllrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 2563) :=
  EmptyBox.join 3 9503 case28lllllllrrllrl case28lllllllrrllrr

theorem case28lllllllrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) :=
  EmptyBox.join 5 2563 case28lllllllrrlll case28lllllllrrllr

theorem case28lllllllrrlrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) 3 9503) 1 24342) :=
  EmptyBox.join 4 8708 case28lllllllrrlrlrrl case28lllllllrrlrlrrr

theorem case28lllllllrrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) 3 9503) :=
  EmptyBox.join 1 24342 case28lllllllrrlrlrl case28lllllllrrlrlrr

theorem case28lllllllrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) :=
  EmptyBox.join 3 9503 case28lllllllrrlrll case28lllllllrrlrlr

theorem case28lllllllrrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) 3 9503) 1 23784) :=
  EmptyBox.join 4 8962 case28lllllllrrlrrrrl case28lllllllrrlrrrrr

theorem case28lllllllrrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) 3 9503) :=
  EmptyBox.join 1 23784 case28lllllllrrlrrrl case28lllllllrrlrrrr

theorem case28lllllllrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) 5 3540) :=
  EmptyBox.join 3 9503 case28lllllllrrlrrl case28lllllllrrlrrr

theorem case28lllllllrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) 2 10872) :=
  EmptyBox.join 5 3540 case28lllllllrrlrl case28lllllllrrlrr

theorem case28lllllllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) 5 6103) :=
  EmptyBox.join 2 10872 case28lllllllrrll case28lllllllrrlr

theorem case28lllllllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) 4 6393) :=
  EmptyBox.join 5 6103 case28lllllllrrl case28lllllllrrr

theorem case28lllllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 6881) :=
  EmptyBox.join 4 6393 case28lllllllrl case28lllllllrr

theorem case28lllllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) :=
  EmptyBox.join 2 6881 case28llllllll case28lllllllr

theorem case28llllllrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 4 15653) 2 8216) 3 8619) :=
  EmptyBox.join 4 13438 case28llllllrllrrl case28llllllrllrrr

theorem case28llllllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 4 15653) 2 8216) :=
  EmptyBox.join 3 8619 case28llllllrllrl case28llllllrllrr

theorem case28llllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 4 15653) :=
  EmptyBox.join 2 8216 case28llllllrlll case28llllllrllr

theorem case28llllllrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 4 15653) 2 9503) :=
  EmptyBox.join 3 6906 case28llllllrlrrl case28llllllrlrrr

theorem case28llllllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 4 15653) :=
  EmptyBox.join 2 9503 case28llllllrlrl case28llllllrlrr

theorem case28llllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) :=
  EmptyBox.join 4 15653 case28llllllrll case28llllllrlr

theorem case28llllllrrrlrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 2 8153) 4 15653) 29 30658) 3 9503) 2 12043) :=
  EmptyBox.join 1 23265 case28llllllrrrlrrll case28llllllrrrlrrlr

theorem case28llllllrrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 2 8153) 4 15653) 29 30658) 3 9503) :=
  EmptyBox.join 2 12043 case28llllllrrrlrrl case28llllllrrrlrrr

theorem case28llllllrrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 2 8153) 4 15653) 29 30658) :=
  EmptyBox.join 3 9503 case28llllllrrrlrl case28llllllrrrlrr

theorem case28llllllrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 2 8153) 4 15653) :=
  EmptyBox.join 29 30658 case28llllllrrrll case28llllllrrrlr

theorem case28llllllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) 2 8153) :=
  EmptyBox.join 4 15653 case28llllllrrrl case28llllllrrrr

theorem case28llllllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 5493) :=
  EmptyBox.join 2 8153 case28llllllrrl case28llllllrrr

theorem case28llllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) :=
  EmptyBox.join 5 5493 case28llllllrl case28llllllrr

theorem case28llllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) :=
  EmptyBox.join 4 11023 case28lllllll case28llllllr

theorem case28lllllrlllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) 4 3708) 5 3612) 2 2943) :=
  EmptyBox.join 4 5021 case28lllllrlllllrlll case28lllllrlllllrllr

theorem case28lllllrlllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) 4 3708) 5 3612) :=
  EmptyBox.join 2 2943 case28lllllrlllllrll case28lllllrlllllrlr

theorem case28lllllrlllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) 4 3708) :=
  EmptyBox.join 5 3612 case28lllllrlllllrl case28lllllrlllllrr

theorem case28lllllrlllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) :=
  EmptyBox.join 4 3708 case28lllllrllllll case28lllllrlllllr

theorem case28lllllrllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) 29 78424) :=
  EmptyBox.join 5 3612 case28lllllrllllrll case28lllllrllllrlr

theorem case28lllllrllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 2 5512) :=
  EmptyBox.join 29 78424 case28lllllrllllrl case28lllllrllllrr

theorem case28lllllrllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) :=
  EmptyBox.join 2 5512 case28lllllrlllll case28lllllrllllr

theorem case28lllllrlllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 29 78424) 1 24921) :=
  EmptyBox.join 20 2902 case28lllllrlllrlrl case28lllllrlllrlrr

theorem case28lllllrlllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) 29 78424) :=
  EmptyBox.join 1 24921 case28lllllrlllrll case28lllllrlllrlr

theorem case28lllllrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 2 9503) :=
  EmptyBox.join 29 78424 case28lllllrlllrl case28lllllrlllrr

theorem case28lllllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) :=
  EmptyBox.join 2 9503 case28lllllrllll case28lllllrlllr

theorem case28lllllrllrlllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3415) 4 9078) 2 3197) :=
  EmptyBox.join 29 63166 case28lllllrllrlllrlrl case28lllllrllrlllrlrr

theorem case28lllllrllrlllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3415) 4 9078) :=
  EmptyBox.join 2 3197 case28lllllrllrlllrll case28lllllrllrlllrlr

theorem case28lllllrllrlllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3415) 4 9078) :=
  EmptyBox.join 2 3197 case28lllllrllrlllrrl case28lllllrllrlllrrr

theorem case28lllllrllrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3415) :=
  EmptyBox.join 4 9078 case28lllllrllrlllrl case28lllllrllrlllrr

theorem case28lllllrllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) :=
  EmptyBox.join 5 3415 case28lllllrllrllll case28lllllrllrlllr

theorem case28lllllrllrllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 3 9503) 4 9078) :=
  EmptyBox.join 4 7950 case28lllllrllrllrlrll case28lllllrllrllrlrlr

theorem case28lllllrllrllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 3 9503) :=
  EmptyBox.join 4 9078 case28lllllrllrllrlrl case28lllllrllrllrlrr

theorem case28lllllrllrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) :=
  EmptyBox.join 3 9503 case28lllllrllrllrll case28lllllrllrllrlr

theorem case28lllllrllrllrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 29 63166) 3 9503) 4 9078) :=
  EmptyBox.join 1 23265 case28lllllrllrllrrlrll case28lllllrllrllrrlrlr

theorem case28lllllrllrllrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 29 63166) 3 9503) 4 9078) :=
  EmptyBox.join 1 23265 case28lllllrllrllrrlrrl case28lllllrllrllrrlrrr

theorem case28lllllrllrllrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 29 63166) 3 9503) :=
  EmptyBox.join 4 9078 case28lllllrllrllrrlrl case28lllllrllrllrrlrr

theorem case28lllllrllrllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) 29 63166) :=
  EmptyBox.join 3 9503 case28lllllrllrllrrll case28lllllrllrllrrlr

theorem case28lllllrllrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) 5 3612) :=
  EmptyBox.join 29 63166 case28lllllrllrllrrl case28lllllrllrllrrr

theorem case28lllllrllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 2 5512) :=
  EmptyBox.join 5 3612 case28lllllrllrllrl case28lllllrllrllrr

theorem case28lllllrllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) :=
  EmptyBox.join 2 5512 case28lllllrllrlll case28lllllrllrllr

theorem case28lllllrllrlrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 29 63401) 5 3612) 1 23460) 1 27369) 3 9503) :=
  EmptyBox.join 20 3765 case28lllllrllrlrlrrrrl case28lllllrllrlrlrrrrr

theorem case28lllllrllrlrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 29 63401) 5 3612) 1 23460) 1 27369) :=
  EmptyBox.join 3 9503 case28lllllrllrlrlrrrl case28lllllrllrlrlrrrr

theorem case28lllllrllrlrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 29 63401) 5 3612) 1 23460) :=
  EmptyBox.join 1 27369 case28lllllrllrlrlrrl case28lllllrllrlrlrrr

theorem case28lllllrllrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 29 63401) 5 3612) :=
  EmptyBox.join 1 23460 case28lllllrllrlrlrl case28lllllrllrlrlrr

theorem case28lllllrllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) 29 63401) :=
  EmptyBox.join 5 3612 case28lllllrllrlrll case28lllllrllrlrlr

theorem case28lllllrllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) 2 9503) :=
  EmptyBox.join 29 63401 case28lllllrllrlrl case28lllllrllrlrr

theorem case28lllllrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) 29 78424) :=
  EmptyBox.join 2 9503 case28lllllrllrll case28lllllrllrlr

theorem case28lllllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 4 6393) :=
  EmptyBox.join 29 78424 case28lllllrllrl case28lllllrllrr

theorem case28lllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) :=
  EmptyBox.join 4 6393 case28lllllrlll case28lllllrllr

theorem case28lllllrlrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) 4 6393) 29 78424) :=
  EmptyBox.join 2 4814 case28lllllrlrlrll case28lllllrlrlrlr

theorem case28lllllrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) 4 6393) :=
  EmptyBox.join 29 78424 case28lllllrlrlrl case28lllllrlrlrr

theorem case28lllllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) :=
  EmptyBox.join 4 6393 case28lllllrlrll case28lllllrlrlr

theorem case28lllllrlrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) 4 6393) 29 78424) 29 65520) :=
  EmptyBox.join 1 25318 case28lllllrlrrrlll case28lllllrlrrrllr

theorem case28lllllrlrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) 4 6393) 29 78424) :=
  EmptyBox.join 29 65520 case28lllllrlrrrll case28lllllrlrrrlr

theorem case28lllllrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) 4 6393) :=
  EmptyBox.join 29 78424 case28lllllrlrrrl case28lllllrlrrrr

theorem case28lllllrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) 2 8300) :=
  EmptyBox.join 4 6393 case28lllllrlrrl case28lllllrlrrr

theorem case28lllllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 5 6227) :=
  EmptyBox.join 2 8300 case28lllllrlrl case28lllllrlrr

theorem case28lllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) :=
  EmptyBox.join 5 6227 case28lllllrll case28lllllrlr

theorem case28lllllrrllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) :=
  EmptyBox.join 29 78424 case28lllllrrllrlll case28lllllrrllrllr

theorem case28lllllrrllrlrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) 29 78424) 4 13708) 5 3708) 1 23265) :=
  EmptyBox.join 20 3080 case28lllllrrllrlrllrrl case28lllllrrllrlrllrrr

theorem case28lllllrrllrlrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) 29 78424) 4 13708) 5 3708) :=
  EmptyBox.join 1 23265 case28lllllrrllrlrllrl case28lllllrrllrlrllrr

theorem case28lllllrrllrlrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) 29 78424) 4 13708) :=
  EmptyBox.join 5 3708 case28lllllrrllrlrlll case28lllllrrllrlrllr

theorem case28lllllrrllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) 29 78424) :=
  EmptyBox.join 4 13708 case28lllllrrllrlrll case28lllllrrllrlrlr

theorem case28lllllrrllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) 2 5512) :=
  EmptyBox.join 29 78424 case28lllllrrllrlrl case28lllllrrllrlrr

theorem case28lllllrrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) 4 15653) :=
  EmptyBox.join 2 5512 case28lllllrrllrll case28lllllrrllrlr

theorem case28lllllrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 3 9503) :=
  EmptyBox.join 4 15653 case28lllllrrllrl case28lllllrrllrr

theorem case28lllllrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) :=
  EmptyBox.join 3 9503 case28lllllrrlll case28lllllrrllr

theorem case28lllllrrlrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 4 15653) 3 9503) 29 78424) :=
  EmptyBox.join 4 13626 case28lllllrrlrllrll case28lllllrrlrllrlr

theorem case28lllllrrlrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 4 15653) 3 9503) :=
  EmptyBox.join 29 78424 case28lllllrrlrllrl case28lllllrrlrllrr

theorem case28lllllrrlrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 4 15653) :=
  EmptyBox.join 3 9503 case28lllllrrlrlll case28lllllrrlrllr

theorem case28lllllrrlrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 4 15653) 3 9503) :=
  EmptyBox.join 2 2838 case28lllllrrlrlrrl case28lllllrrlrlrrr

theorem case28lllllrrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 4 15653) :=
  EmptyBox.join 3 9503 case28lllllrrlrlrl case28lllllrrlrlrr

theorem case28lllllrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) :=
  EmptyBox.join 4 15653 case28lllllrrlrll case28lllllrrlrlr

theorem case28lllllrrlrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 3 9503) 4 15653) 29 78424) :=
  EmptyBox.join 4 13708 case28lllllrrlrrrlll case28lllllrrlrrrllr

theorem case28lllllrrlrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 3 9503) 4 15653) :=
  EmptyBox.join 29 78424 case28lllllrrlrrrll case28lllllrrlrrrlr

theorem case28lllllrrlrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 3 9503) 4 15653) 2 7827) :=
  EmptyBox.join 4 17597 case28lllllrrlrrrrll case28lllllrrlrrrrlr

theorem case28lllllrrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 3 9503) 4 15653) :=
  EmptyBox.join 2 7827 case28lllllrrlrrrrl case28lllllrrlrrrrr

theorem case28lllllrrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) 3 9503) :=
  EmptyBox.join 4 15653 case28lllllrrlrrrl case28lllllrrlrrrr

theorem case28lllllrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) 2 5512) :=
  EmptyBox.join 3 9503 case28lllllrrlrrl case28lllllrrlrrr

theorem case28lllllrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 5 6393) :=
  EmptyBox.join 2 5512 case28lllllrrlrl case28lllllrrlrr

theorem case28lllllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) :=
  EmptyBox.join 5 6393 case28lllllrrll case28lllllrrlr

theorem case28lllllrrrrlllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15173) 29 78424) 20 3503) 1 25887) :=
  EmptyBox.join 1 28777 case28lllllrrrrlllrrl case28lllllrrrrlllrrr

theorem case28lllllrrrrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15173) 29 78424) 20 3503) :=
  EmptyBox.join 1 25887 case28lllllrrrrlllrl case28lllllrrrrlllrr

theorem case28lllllrrrrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15173) 29 78424) :=
  EmptyBox.join 20 3503 case28lllllrrrrllll case28lllllrrrrlllr

theorem case28lllllrrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15173) :=
  EmptyBox.join 29 78424 case28lllllrrrrlll case28lllllrrrrllr

theorem case28lllllrrrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15173) :=
  EmptyBox.join 1 25229 case28lllllrrrrlrl case28lllllrrrrlrr

theorem case28lllllrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) :=
  EmptyBox.join 4 15173 case28lllllrrrrll case28lllllrrrrlr

theorem case28lllllrrrrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15653) 1 24254) :=
  EmptyBox.join 1 27830 case28lllllrrrrrlrl case28lllllrrrrrlrr

theorem case28lllllrrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) 4 15653) :=
  EmptyBox.join 1 24254 case28lllllrrrrrll case28lllllrrrrrlr

theorem case28lllllrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) 5 6393) :=
  EmptyBox.join 4 15653 case28lllllrrrrrl case28lllllrrrrrr

theorem case28lllllrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) 3 9503) :=
  EmptyBox.join 5 6393 case28lllllrrrrl case28lllllrrrrr

theorem case28lllllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) 2 9503) :=
  EmptyBox.join 3 9503 case28lllllrrrl case28lllllrrrr

theorem case28lllllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) 4 11023) :=
  EmptyBox.join 2 9503 case28lllllrrl case28lllllrrr

theorem case28lllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) 29 52117) :=
  EmptyBox.join 4 11023 case28lllllrl case28lllllrr

theorem case28lllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 5 11023) :=
  EmptyBox.join 29 52117 case28llllll case28lllllr

theorem case28llll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 5 11023 case28lllll case28llllr

theorem case28lllrrllrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 3 9492) 4 15653) 2 5512) 29 48790) 5 6393) :=
  EmptyBox.join 4 17500 case28lllrrllrrrrrl case28lllrrllrrrrrr

theorem case28lllrrllrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 3 9492) 4 15653) 2 5512) 29 48790) :=
  EmptyBox.join 5 6393 case28lllrrllrrrrl case28lllrrllrrrrr

theorem case28lllrrllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 3 9492) 4 15653) 2 5512) :=
  EmptyBox.join 29 48790 case28lllrrllrrrl case28lllrrllrrrr

theorem case28lllrrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 3 9492) 4 15653) :=
  EmptyBox.join 2 5512 case28lllrrllrrl case28lllrrllrrr

theorem case28lllrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 3 9492) :=
  EmptyBox.join 4 15653 case28lllrrllrl case28lllrrllrr

theorem case28lllrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) :=
  EmptyBox.join 3 9492 case28lllrrlll case28lllrrllr

theorem case28lllrrlrllrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) 3 5179) 3 7185) 5 3708) 4 15653) :=
  EmptyBox.join 29 52390 case28lllrrlrllrrrrl case28lllrrlrllrrrrr

theorem case28lllrrlrllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) 3 5179) 3 7185) 5 3708) :=
  EmptyBox.join 4 15653 case28lllrrlrllrrrl case28lllrrlrllrrrr

theorem case28lllrrlrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) 3 5179) 3 7185) :=
  EmptyBox.join 5 3708 case28lllrrlrllrrl case28lllrrlrllrrr

theorem case28lllrrlrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) 3 5179) :=
  EmptyBox.join 3 7185 case28lllrrlrllrl case28lllrrlrllrr

theorem case28lllrrlrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) :=
  EmptyBox.join 3 5179 case28lllrrlrlll case28lllrrlrllr

theorem case28lllrrlrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) 4 15653) :=
  EmptyBox.join 1 25887 case28lllrrlrlrrl case28lllrrlrlrrr

theorem case28lllrrlrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 3 8930) :=
  EmptyBox.join 4 15653 case28lllrrlrlrl case28lllrrlrlrr

theorem case28lllrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) :=
  EmptyBox.join 3 8930 case28lllrrlrll case28lllrrlrlr

theorem case28lllrrlrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 1 24428) 3 9503) :=
  EmptyBox.join 1 27931 case28lllrrlrrlrrl case28lllrrlrrlrrr

theorem case28lllrrlrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 1 24428) :=
  EmptyBox.join 3 9503 case28lllrrlrrlrl case28lllrrlrrlrr

theorem case28lllrrlrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) :=
  EmptyBox.join 1 24428 case28lllrrlrrll case28lllrrlrrlr

theorem case28lllrrlrrrllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 20 9502) 29 48790) 2 13494) 2 11818) 5 9078) :=
  EmptyBox.join 4 17597 case28lllrrlrrrllrlrll case28lllrrlrrrllrlrlr

theorem case28lllrrlrrrllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 20 9502) 29 48790) 2 13494) 2 11818) :=
  EmptyBox.join 5 9078 case28lllrrlrrrllrlrl case28lllrrlrrrllrlrr

theorem case28lllrrlrrrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 20 9502) 29 48790) 2 13494) :=
  EmptyBox.join 2 11818 case28lllrrlrrrllrll case28lllrrlrrrllrlr

theorem case28lllrrlrrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 20 9502) 29 48790) :=
  EmptyBox.join 2 13494 case28lllrrlrrrllrl case28lllrrlrrrllrr

theorem case28lllrrlrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 20 9502) :=
  EmptyBox.join 29 48790 case28lllrrlrrrlll case28lllrrlrrrllr

theorem case28lllrrlrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) :=
  EmptyBox.join 20 9502 case28lllrrlrrrll case28lllrrlrrrlr

theorem case28lllrrlrrrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) 1 24412) :=
  EmptyBox.join 1 27922 case28lllrrlrrrrllrl case28lllrrlrrrrllrr

theorem case28lllrrlrrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) :=
  EmptyBox.join 1 24412 case28lllrrlrrrrlll case28lllrrlrrrrllr

theorem case28lllrrlrrrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) 2 12582) :=
  EmptyBox.join 1 24285 case28lllrrlrrrrlrl case28lllrrlrrrrlrr

theorem case28lllrrlrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) 29 65520) :=
  EmptyBox.join 2 12582 case28lllrrlrrrrll case28lllrrlrrrrlr

theorem case28lllrrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) 3 9503) :=
  EmptyBox.join 29 65520 case28lllrrlrrrrl case28lllrrlrrrrr

theorem case28lllrrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) 4 15653) :=
  EmptyBox.join 3 9503 case28lllrrlrrrl case28lllrrlrrrr

theorem case28lllrrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) 5 6393) :=
  EmptyBox.join 4 15653 case28lllrrlrrl case28lllrrlrrr

theorem case28lllrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 9503) :=
  EmptyBox.join 5 6393 case28lllrrlrl case28lllrrlrr

theorem case28lllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 2 9503 case28lllrrll case28lllrrlr

theorem case28lllrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 3 9503) :=
  EmptyBox.join 29 50571 case28lllrrrrl case28lllrrrrr

theorem case28lllrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 3 9503 case28lllrrrl case28lllrrrr

theorem case28lllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) :=
  EmptyBox.join 5 11023 case28lllrrl case28lllrrr

theorem case28lllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 4 11023 case28lllrl case28lllrr

theorem case28lll : EmptyBox (config 22 28) (setHi (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) 20 14060) :=
  EmptyBox.join 20 6202 case28llll case28lllr

theorem case28ll : EmptyBox (config 22 28) (setHi (setHi (seed (config 22 28)) 4 19005) 5 19005) :=
  EmptyBox.join 20 14060 case28lll case28llr

theorem case28l : EmptyBox (config 22 28) (setHi (seed (config 22 28)) 4 19005) :=
  EmptyBox.join 5 19005 case28ll case28lr

theorem case28rlllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) :=
  EmptyBox.join 2 5512 case28rlllllrlll case28rlllllrllr

theorem case28rlllllrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) :=
  EmptyBox.join 2 5512 case28rlllllrlrll case28rlllllrlrlr

theorem case28rlllllrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) 2 5512) :=
  EmptyBox.join 4 22625 case28rlllllrlrrrl case28rlllllrlrrrr

theorem case28rlllllrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) 20 6202) :=
  EmptyBox.join 2 5512 case28rlllllrlrrl case28rlllllrlrrr

theorem case28rlllllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) 3 9387) :=
  EmptyBox.join 20 6202 case28rlllllrlrl case28rlllllrlrr

theorem case28rlllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) 20 14060) :=
  EmptyBox.join 3 9387 case28rlllllrll case28rlllllrlr

theorem case28rlllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 29 38432) :=
  EmptyBox.join 20 14060 case28rlllllrl case28rlllllrr

theorem case28rlllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) :=
  EmptyBox.join 29 38432 case28rllllll case28rlllllr

theorem case28rllllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) :=
  EmptyBox.join 3 6881 case28rllllrllll case28rllllrlllr

theorem case28rllllrllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 3 4271) :=
  EmptyBox.join 5 3708 case28rllllrllrlrl case28rllllrllrlrr

theorem case28rllllrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) :=
  EmptyBox.join 3 4271 case28rllllrllrll case28rllllrllrlr

theorem case28rllllrllrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) 1 25887) :=
  EmptyBox.join 2 13136 case28rllllrllrrlrl case28rllllrllrrlrr

theorem case28rllllrllrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) 4 22727) :=
  EmptyBox.join 1 25887 case28rllllrllrrll case28rllllrllrrlr

theorem case28rllllrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) 3 7363) :=
  EmptyBox.join 4 22727 case28rllllrllrrl case28rllllrllrrr

theorem case28rllllrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 20 6202) :=
  EmptyBox.join 3 7363 case28rllllrllrl case28rllllrllrr

theorem case28rllllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) :=
  EmptyBox.join 20 6202 case28rllllrlll case28rllllrllr

theorem case28rllllrlrrlrllrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) 3 5313) :=
  EmptyBox.join 4 21164 case28rllllrlrrlrllrrl case28rllllrlrrlrllrrr

theorem case28rllllrlrrlrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) 2 13188) :=
  EmptyBox.join 3 5313 case28rllllrlrrlrllrl case28rllllrlrrlrllrr

theorem case28rllllrlrrlrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) 3 9160) :=
  EmptyBox.join 2 13188 case28rllllrlrrlrlll case28rllllrlrrlrllr

theorem case28rllllrlrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) 4 22727) :=
  EmptyBox.join 3 9160 case28rllllrlrrlrll case28rllllrlrrlrlr

theorem case28rllllrlrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 7876) :=
  EmptyBox.join 4 22727 case28rllllrlrrlrl case28rllllrlrrlrr

theorem case28rllllrlrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) :=
  EmptyBox.join 20 7876 case28rllllrlrrll case28rllllrlrrlr

theorem case28rllllrlrrrrrllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 13370) 2 11746) 4 21161) :=
  EmptyBox.join 5 8338 case28rllllrlrrrrrllllrll case28rllllrlrrrrrllllrlr

theorem case28rllllrlrrrrrllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 13370) 2 11746) :=
  EmptyBox.join 4 21161 case28rllllrlrrrrrllllrl case28rllllrlrrrrrllllrr

theorem case28rllllrlrrrrrllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 13370) :=
  EmptyBox.join 2 11746 case28rllllrlrrrrrlllll case28rllllrlrrrrrllllr

theorem case28rllllrlrrrrrlllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 13370) 5 8338) :=
  EmptyBox.join 4 21161 case28rllllrlrrrrrlllrll case28rllllrlrrrrrlllrlr

theorem case28rllllrlrrrrrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 13370) :=
  EmptyBox.join 5 8338 case28rllllrlrrrrrlllrl case28rllllrlrrrrrlllrr

theorem case28rllllrlrrrrrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) :=
  EmptyBox.join 2 13370 case28rllllrlrrrrrllll case28rllllrlrrrrrlllr

theorem case28rllllrlrrrrrllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) 2 12901) :=
  EmptyBox.join 1 27085 case28rllllrlrrrrrllrll case28rllllrlrrrrrllrlr

theorem case28rllllrlrrrrrllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 3 8937) :=
  EmptyBox.join 2 12901 case28rllllrlrrrrrllrl case28rllllrlrrrrrllrr

theorem case28rllllrlrrrrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) :=
  EmptyBox.join 3 8937 case28rllllrlrrrrrlll case28rllllrlrrrrrllr

theorem case28rllllrlrrrrrlrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) 1 30603) :=
  EmptyBox.join 3 8730 case28rllllrlrrrrrlrll case28rllllrlrrrrrlrlr

theorem case28rllllrlrrrrrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) 1 28690) :=
  EmptyBox.join 1 30603 case28rllllrlrrrrrlrl case28rllllrlrrrrrlrr

theorem case28rllllrlrrrrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) :=
  EmptyBox.join 1 28690 case28rllllrlrrrrrll case28rllllrlrrrrrlr

theorem case28rllllrlrrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) 4 22723) :=
  EmptyBox.join 1 28982 case28rllllrlrrrrrrl case28rllllrlrrrrrrr

theorem case28rllllrlrrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) 1 25285) :=
  EmptyBox.join 4 22723 case28rllllrlrrrrrl case28rllllrlrrrrrr

theorem case28rllllrlrrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) 20 6891) :=
  EmptyBox.join 1 25285 case28rllllrlrrrrl case28rllllrlrrrrr

theorem case28rllllrlrrr : EmptyBox (config 22 28) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) 29 50415) :=
  EmptyBox.join 20 6891 case28rllllrlrrrl case28rllllrlrrrr

theorem case28rllllrlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) 29 38432) :=
  EmptyBox.join 29 50415 case28rllllrlrrl case28rllllrlrrr

theorem case28rllllrlr : EmptyBox (config 22 28) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) 5 6393) :=
  EmptyBox.join 29 38432 case28rllllrlrl case28rllllrlrr

theorem case28rllllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) 20 14060) :=
  EmptyBox.join 5 6393 case28rllllrll case28rllllrlr

theorem case28rllllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) 2 9503) :=
  EmptyBox.join 20 14060 case28rllllrl case28rllllrr

theorem case28rllll : EmptyBox (config 22 28) (setHi (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 4 25423) :=
  EmptyBox.join 2 9503 case28rlllll case28rllllr

theorem case28rlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) :=
  EmptyBox.join 4 25423 case28rllll case28rlllr

theorem case28rllrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 29 86197) 4 25018) 20 14060) :=
  EmptyBox.join 2 9503 case28rllrllll case28rllrlllr

theorem case28rllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 29 86197) 4 25018) :=
  EmptyBox.join 20 14060 case28rllrlll case28rllrllr

theorem case28rllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) 29 86197) :=
  EmptyBox.join 4 25018 case28rllrll case28rllrlr

theorem case28rllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 65520) :=
  EmptyBox.join 29 86197 case28rllrl case28rllrr

theorem case28rll : EmptyBox (config 22 28) (setHi (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) :=
  EmptyBox.join 29 65520 case28rlll case28rllr

theorem case28rlrrlllrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) 4 24785) 29 61201) 2 7208) 20 14060) 4 22357) :=
  EmptyBox.join 3 9503 case28rlrrlllrlll case28rlrrlllrllr

theorem case28rlrrlllrl : EmptyBox (config 22 28) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) 4 24785) 29 61201) 2 7208) 20 14060) :=
  EmptyBox.join 4 22357 case28rlrrlllrll case28rlrrlllrlr

theorem case28rlrrlllr : EmptyBox (config 22 28) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) 4 24785) 29 61201) 2 7208) :=
  EmptyBox.join 20 14060 case28rlrrlllrl case28rlrrlllrr

theorem case28rlrrlll : EmptyBox (config 22 28) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) 4 24785) 29 61201) :=
  EmptyBox.join 2 7208 case28rlrrllll case28rlrrlllr

theorem case28rlrrll : EmptyBox (config 22 28) (setHi (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) 4 24785) :=
  EmptyBox.join 29 61201 case28rlrrlll case28rlrrllr

theorem case28rlrrl : EmptyBox (config 22 28) (setHi (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) 29 77040) :=
  EmptyBox.join 4 24785 case28rlrrll case28rlrrlr

theorem case28rlrr : EmptyBox (config 22 28) (setLo (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) 29 49732) :=
  EmptyBox.join 29 77040 case28rlrrl case28rlrrr

theorem case28rlr : EmptyBox (config 22 28) (setLo (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) 5 11023) :=
  EmptyBox.join 29 49732 case28rlrl case28rlrr

theorem case28rl : EmptyBox (config 22 28) (setHi (setLo (seed (config 22 28)) 4 19005) 5 19005) :=
  EmptyBox.join 5 11023 case28rll case28rlr

theorem case28r : EmptyBox (config 22 28) (setLo (seed (config 22 28)) 4 19005) :=
  EmptyBox.join 5 19005 case28rl case28rr

theorem case28 : EmptyBox (config 22 28) (seed (config 22 28)) :=
  EmptyBox.join 4 19005 case28l case28r

theorem done28 : rejects (config 22 28) := EmptyBox.done case28

theorem case32lllllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) :=
  EmptyBox.join 2 21896 case32llllllll case32lllllllr

theorem case32llllllrlrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) 29 28728) 3 23560) :=
  EmptyBox.join 2 21896 case32llllllrlrll case32llllllrlrlr

theorem case32llllllrlr : EmptyBox (config 22 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) 29 28728) :=
  EmptyBox.join 3 23560 case32llllllrlrl case32llllllrlrr

theorem case32llllllrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) :=
  EmptyBox.join 29 28728 case32llllllrll case32llllllrlr

theorem case32llllllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) :=
  EmptyBox.join 4 3352 case32llllllrl case32llllllrr

theorem case32llllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) :=
  EmptyBox.join 5 6393 case32lllllll case32llllllr

theorem case32lllllrrlllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 29 37154) 2 21875) :=
  EmptyBox.join 3 24327 case32lllllrrlllrl case32lllllrrlllrr

theorem case32lllllrrlll : EmptyBox (config 22 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 29 37154) :=
  EmptyBox.join 2 21875 case32lllllrrllll case32lllllrrlllr

theorem case32lllllrrllrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 29 37154) 3 23265) :=
  EmptyBox.join 2 20375 case32lllllrrllrll case32lllllrrllrlr

theorem case32lllllrrllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 29 37154) :=
  EmptyBox.join 3 23265 case32lllllrrllrl case32lllllrrllrr

theorem case32lllllrrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) :=
  EmptyBox.join 29 37154 case32lllllrrlll case32lllllrrllr

theorem case32lllllrrl : EmptyBox (config 22 32) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) :=
  EmptyBox.join 20 14060 case32lllllrrll case32lllllrrlr

theorem case32lllllrrrlll : EmptyBox (config 22 32) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 20 6202) 3 23265) :=
  EmptyBox.join 2 21808 case32lllllrrrllll case32lllllrrrlllr

theorem case32lllllrrrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) 20 6202) :=
  EmptyBox.join 3 23265 case32lllllrrrlll case32lllllrrrllr

theorem case32lllllrrrl : EmptyBox (config 22 32) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) 20 14060) :=
  EmptyBox.join 20 6202 case32lllllrrrll case32lllllrrrlr

theorem case32lllllrrr : EmptyBox (config 22 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) 4 3352) :=
  EmptyBox.join 20 14060 case32lllllrrrl case32lllllrrrr

theorem case32lllllrr : EmptyBox (config 22 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 29 28728) :=
  EmptyBox.join 4 3352 case32lllllrrl case32lllllrrr

theorem case32lllllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) :=
  EmptyBox.join 29 28728 case32lllllrl case32lllllrr

theorem case32lllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) :=
  EmptyBox.join 5 11023 case32llllll case32lllllr

theorem case32llllrlrllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) 2 29440) 29 28728) :=
  EmptyBox.join 5 8988 case32llllrlrllrl case32llllrlrllrr

theorem case32llllrlrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) 2 29440) :=
  EmptyBox.join 29 28728 case32llllrlrlll case32llllrlrllr

theorem case32llllrlrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) 4 3352) :=
  EmptyBox.join 2 29440 case32llllrlrll case32llllrlrlr

theorem case32llllrlr : EmptyBox (config 22 32) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 5 6393) :=
  EmptyBox.join 4 3352 case32llllrlrl case32llllrlrr

theorem case32llllrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) :=
  EmptyBox.join 5 6393 case32llllrll case32llllrlr

theorem case32llllrrlll : EmptyBox (config 22 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 5 15433) 3 24479) :=
  EmptyBox.join 2 28777 case32llllrrllll case32llllrrlllr

theorem case32llllrrllrr : EmptyBox (config 22 32) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 5 15433) 3 24479) 29 28728) :=
  EmptyBox.join 2 28941 case32llllrrllrrl case32llllrrllrrr

theorem case32llllrrllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 5 15433) 3 24479) :=
  EmptyBox.join 29 28728 case32llllrrllrl case32llllrrllrr

theorem case32llllrrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 5 15433) :=
  EmptyBox.join 3 24479 case32llllrrlll case32llllrrllr

theorem case32llllrrlr : EmptyBox (config 22 32) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 5 15433) :=
  EmptyBox.join 3 25020 case32llllrrlrl case32llllrrlrr

theorem case32llllrrl : EmptyBox (config 22 32) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) :=
  EmptyBox.join 5 15433 case32llllrrll case32llllrrlr

theorem case32llllrrrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 3 23265) 20 14060) :=
  EmptyBox.join 5 15653 case32llllrrrlll case32llllrrrllr

theorem case32llllrrrl : EmptyBox (config 22 32) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) 3 23265) :=
  EmptyBox.join 20 14060 case32llllrrrll case32llllrrrlr

theorem case32llllrrr : EmptyBox (config 22 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) 4 4377) :=
  EmptyBox.join 3 23265 case32llllrrrl case32llllrrrr

theorem case32llllrr : EmptyBox (config 22 32) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) 5 11023) :=
  EmptyBox.join 4 4377 case32llllrrl case32llllrrr

theorem case32llllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) 2 25887) :=
  EmptyBox.join 5 11023 case32llllrl case32llllrr

theorem case32llll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 7982) :=
  EmptyBox.join 2 25887 case32lllll case32llllr

theorem case32lll : EmptyBox (config 22 32) (setHi (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 7982 case32llll case32lllr

theorem case32llrllllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 4 2806) :=
  EmptyBox.join 2 25887 case32llrlllllll case32llrllllllr

theorem case32llrlllllrllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 4 2806) 20 14060) 20 6202) 2 23265) :=
  EmptyBox.join 1 7755 case32llrlllllrllrl case32llrlllllrllrr

theorem case32llrlllllrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 4 2806) 20 14060) 20 6202) :=
  EmptyBox.join 2 23265 case32llrlllllrlll case32llrlllllrllr

theorem case32llrlllllrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 4 2806) 20 14060) :=
  EmptyBox.join 20 6202 case32llrlllllrll case32llrlllllrlr

theorem case32llrlllllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 4 2806) :=
  EmptyBox.join 20 14060 case32llrlllllrl case32llrlllllrr

theorem case32llrlllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) :=
  EmptyBox.join 4 2806 case32llrllllll case32llrlllllr

theorem case32llrllllrrrlrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) 4 3374) 29 60426) 2 28308) 5 9078) 3 23265) :=
  EmptyBox.join 29 53677 case32llrllllrrrlrlll case32llrllllrrrlrllr

theorem case32llrllllrrrlrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) 4 3374) 29 60426) 2 28308) 5 9078) :=
  EmptyBox.join 3 23265 case32llrllllrrrlrll case32llrllllrrrlrlr

theorem case32llrllllrrrlr : EmptyBox (config 22 32) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) 4 3374) 29 60426) 2 28308) :=
  EmptyBox.join 5 9078 case32llrllllrrrlrl case32llrllllrrrlrr

theorem case32llrllllrrrl : EmptyBox (config 22 32) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) 4 3374) 29 60426) :=
  EmptyBox.join 2 28308 case32llrllllrrrll case32llrllllrrrlr

theorem case32llrllllrrr : EmptyBox (config 22 32) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) 4 3374) :=
  EmptyBox.join 29 60426 case32llrllllrrrl case32llrllllrrrr

theorem case32llrllllrr : EmptyBox (config 22 32) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) 2 25079) :=
  EmptyBox.join 4 3374 case32llrllllrrl case32llrllllrrr

theorem case32llrllllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) 5 6393) :=
  EmptyBox.join 2 25079 case32llrllllrl case32llrllllrr

theorem case32llrllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) :=
  EmptyBox.join 5 6393 case32llrlllll case32llrllllr

theorem case32llrlll : EmptyBox (config 22 32) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) :=
  EmptyBox.join 4 5817 case32llrllll case32llrlllr

theorem case32llrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) :=
  EmptyBox.join 29 76494 case32llrlll case32llrllr

theorem case32llrlrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) 4 5817) :=
  EmptyBox.join 2 25887 case32llrlrlll case32llrlrllr

theorem case32llrlrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) 29 76494) :=
  EmptyBox.join 4 5817 case32llrlrll case32llrlrlr

theorem case32llrlr : EmptyBox (config 22 32) (setLo (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) 5 11023) :=
  EmptyBox.join 29 76494 case32llrlrl case32llrlrr

theorem case32llrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) 4 10030) :=
  EmptyBox.join 5 11023 case32llrll case32llrlr

theorem case32llr : EmptyBox (config 22 32) (setLo (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 4 10030 case32llrl case32llrr

theorem case32ll : EmptyBox (config 22 32) (setHi (setHi (seed (config 22 32)) 4 19005) 5 19005) :=
  EmptyBox.join 29 48790 case32lll case32llr

theorem case32lrllllrl : EmptyBox (config 22 32) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) 29 48790) 5 25216) 4 4241) 29 28728) 20 14060) :=
  EmptyBox.join 20 6202 case32lrllllrll case32lrllllrlr

theorem case32lrllllr : EmptyBox (config 22 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) 29 48790) 5 25216) 4 4241) 29 28728) :=
  EmptyBox.join 20 14060 case32lrllllrl case32lrllllrr

theorem case32lrllll : EmptyBox (config 22 32) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) 29 48790) 5 25216) 4 4241) :=
  EmptyBox.join 29 28728 case32lrlllll case32lrllllr

theorem case32lrlll : EmptyBox (config 22 32) (setHi (setHi (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) 29 48790) 5 25216) :=
  EmptyBox.join 4 4241 case32lrllll case32lrlllr

theorem case32lrll : EmptyBox (config 22 32) (setHi (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) 29 48790) :=
  EmptyBox.join 5 25216 case32lrlll case32lrllr

theorem case32lrl : EmptyBox (config 22 32) (setHi (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) 4 7982) :=
  EmptyBox.join 29 48790 case32lrll case32lrlr

theorem case32lr : EmptyBox (config 22 32) (setLo (setHi (seed (config 22 32)) 4 19005) 5 19005) :=
  EmptyBox.join 4 7982 case32lrl case32lrr

theorem case32l : EmptyBox (config 22 32) (setHi (seed (config 22 32)) 4 19005) :=
  EmptyBox.join 5 19005 case32ll case32lr

theorem case32 : EmptyBox (config 22 32) (seed (config 22 32)) :=
  EmptyBox.join 4 19005 case32l case32r

theorem done32 : rejects (config 22 32) := EmptyBox.done case32

theorem case40lllllllllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3603) :=
  EmptyBox.join 5 3708 case40llllllllllll case40lllllllllllr

theorem case40llllllllllrll : EmptyBox (config 22 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3603) 1 8599) 28 58641) :=
  EmptyBox.join 2 20610 case40llllllllllrlll case40llllllllllrllr

theorem case40llllllllllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3603) 1 8599) :=
  EmptyBox.join 28 58641 case40llllllllllrll case40llllllllllrlr

theorem case40llllllllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3603) :=
  EmptyBox.join 1 8599 case40llllllllllrl case40llllllllllrr

theorem case40llllllllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) :=
  EmptyBox.join 4 3603 case40lllllllllll case40llllllllllr

theorem case40lllllllllrrrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3024) 5 3708) 29 35203) 3 9503) 29 48598) :=
  EmptyBox.join 2 28777 case40lllllllllrrrrrrl case40lllllllllrrrrrrr

theorem case40lllllllllrrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3024) 5 3708) 29 35203) 3 9503) :=
  EmptyBox.join 29 48598 case40lllllllllrrrrrl case40lllllllllrrrrrr

theorem case40lllllllllrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3024) 5 3708) 29 35203) :=
  EmptyBox.join 3 9503 case40lllllllllrrrrl case40lllllllllrrrrr

theorem case40lllllllllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3024) 5 3708) :=
  EmptyBox.join 29 35203 case40lllllllllrrrl case40lllllllllrrrr

theorem case40lllllllllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) 4 3024) :=
  EmptyBox.join 5 3708 case40lllllllllrrl case40lllllllllrrr

theorem case40lllllllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 25887) :=
  EmptyBox.join 4 3024 case40lllllllllrl case40lllllllllrr

theorem case40lllllllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) :=
  EmptyBox.join 2 25887 case40llllllllll case40lllllllllr

theorem case40llllllllrlrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 4 3701) 1 8706) :=
  EmptyBox.join 20 3812 case40llllllllrlrll case40llllllllrlrlr

theorem case40llllllllrlr : EmptyBox (config 22 40) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 4 3701) :=
  EmptyBox.join 1 8706 case40llllllllrlrl case40llllllllrlrr

theorem case40llllllllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) :=
  EmptyBox.join 4 3701 case40llllllllrll case40llllllllrlr

theorem case40llllllllrrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 3 9503) 4 3701) 2 27256) :=
  EmptyBox.join 1 7541 case40llllllllrrrrll case40llllllllrrrrlr

theorem case40llllllllrrrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 3 9503) 4 3701) 2 27256) 5 8707) :=
  EmptyBox.join 2 29571 case40llllllllrrrrrll case40llllllllrrrrrlr

theorem case40llllllllrrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 3 9503) 4 3701) 2 27256) :=
  EmptyBox.join 5 8707 case40llllllllrrrrrl case40llllllllrrrrrr

theorem case40llllllllrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 3 9503) 4 3701) :=
  EmptyBox.join 2 27256 case40llllllllrrrrl case40llllllllrrrrr

theorem case40llllllllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) 3 9503) :=
  EmptyBox.join 4 3701 case40llllllllrrrl case40llllllllrrrr

theorem case40llllllllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) :=
  EmptyBox.join 3 9503 case40llllllllrrl case40llllllllrrr

theorem case40llllllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) :=
  EmptyBox.join 2 23265 case40llllllllrl case40llllllllrr

theorem case40llllllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) :=
  EmptyBox.join 5 6393 case40lllllllll case40llllllllr

theorem case40lllllllrll : EmptyBox (config 22 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 2 23265) :=
  EmptyBox.join 1 7461 case40lllllllrlll case40lllllllrllr

theorem case40lllllllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) :=
  EmptyBox.join 2 23265 case40lllllllrll case40lllllllrlr

theorem case40lllllllrrrrlr : EmptyBox (config 22 40) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 29 35203) 2 23265) 2 27256) 3 9503) :=
  EmptyBox.join 1 6881 case40lllllllrrrrlrl case40lllllllrrrrlrr

theorem case40lllllllrrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 29 35203) 2 23265) 2 27256) :=
  EmptyBox.join 3 9503 case40lllllllrrrrll case40lllllllrrrrlr

theorem case40lllllllrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 29 35203) 2 23265) :=
  EmptyBox.join 2 27256 case40lllllllrrrrl case40lllllllrrrrr

theorem case40lllllllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) 29 35203) :=
  EmptyBox.join 2 23265 case40lllllllrrrl case40lllllllrrrr

theorem case40lllllllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) 5 6393) :=
  EmptyBox.join 29 35203 case40lllllllrrl case40lllllllrrr

theorem case40lllllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6381) :=
  EmptyBox.join 5 6393 case40lllllllrl case40lllllllrr

theorem case40lllllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) :=
  EmptyBox.join 4 6381 case40llllllll case40lllllllr

theorem case40llllllrllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) :=
  EmptyBox.join 5 3708 case40llllllrllrll case40llllllrllrlr

theorem case40llllllrllrrrrll : EmptyBox (config 22 40) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) 2 27256) 5 3708) 29 82969) 29 69620) :=
  EmptyBox.join 2 29571 case40llllllrllrrrrlll case40llllllrllrrrrllr

theorem case40llllllrllrrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) 2 27256) 5 3708) 29 82969) :=
  EmptyBox.join 29 69620 case40llllllrllrrrrll case40llllllrllrrrrlr

theorem case40llllllrllrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) 2 27256) 5 3708) :=
  EmptyBox.join 29 82969 case40llllllrllrrrrl case40llllllrllrrrrr

theorem case40llllllrllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) 2 27256) :=
  EmptyBox.join 5 3708 case40llllllrllrrrl case40llllllrllrrrr

theorem case40llllllrllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3636) :=
  EmptyBox.join 2 27256 case40llllllrllrrl case40llllllrllrrr

theorem case40llllllrllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) :=
  EmptyBox.join 4 3636 case40llllllrllrl case40llllllrllrr

theorem case40llllllrll : EmptyBox (config 22 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) :=
  EmptyBox.join 2 23265 case40llllllrlll case40llllllrllr

theorem case40llllllrlrrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3708) 2 27256) 5 8338) :=
  EmptyBox.join 2 29571 case40llllllrlrrrrll case40llllllrlrrrrlr

theorem case40llllllrlrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3708) 2 27256) :=
  EmptyBox.join 5 8338 case40llllllrlrrrrl case40llllllrlrrrrr

theorem case40llllllrlrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 4 3708) :=
  EmptyBox.join 2 27256 case40llllllrlrrrl case40llllllrlrrrr

theorem case40llllllrlrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) :=
  EmptyBox.join 4 3708 case40llllllrlrrl case40llllllrlrrr

theorem case40llllllrlr : EmptyBox (config 22 40) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) :=
  EmptyBox.join 2 23265 case40llllllrlrl case40llllllrlrr

theorem case40llllllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) :=
  EmptyBox.join 5 6393 case40llllllrll case40llllllrlr

theorem case40llllllrrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) 2 27256) :=
  EmptyBox.join 4 9078 case40llllllrrrrrl case40llllllrrrrrr

theorem case40llllllrrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) 2 23265) :=
  EmptyBox.join 2 27256 case40llllllrrrrl case40llllllrrrrr

theorem case40llllllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) 5 6393) :=
  EmptyBox.join 2 23265 case40llllllrrrl case40llllllrrrr

theorem case40llllllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) 4 6393) :=
  EmptyBox.join 5 6393 case40llllllrrl case40llllllrrr

theorem case40llllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 59954) :=
  EmptyBox.join 4 6393 case40llllllrl case40llllllrr

theorem case40llllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 29 59954 case40lllllll case40llllllr

theorem case40lllllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 48790) :=
  EmptyBox.join 4 6393 case40lllllrrl case40lllllrrr

theorem case40lllllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 29 48790 case40lllllrl case40lllllrr

theorem case40lllll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) :=
  EmptyBox.join 5 11023 case40llllll case40lllllr

theorem case40llllrll : EmptyBox (config 22 40) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 29 65520) 5 11023) :=
  EmptyBox.join 5 6393 case40llllrlll case40llllrllr

theorem case40llllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 29 65520) :=
  EmptyBox.join 5 11023 case40llllrll case40llllrlr

theorem case40llllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) :=
  EmptyBox.join 29 65520 case40llllrl case40llllrr

theorem case40llll : EmptyBox (config 22 40) (setHi (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 4 11023 case40lllll case40llllr

theorem case40lllrlrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 4 6393) 5 11023) 3 9503) :=
  EmptyBox.join 2 23265 case40lllrlrrrl case40lllrlrrrr

theorem case40lllrlrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 4 6393) 5 11023) :=
  EmptyBox.join 3 9503 case40lllrlrrl case40lllrlrrr

theorem case40lllrlr : EmptyBox (config 22 40) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 4 6393) :=
  EmptyBox.join 5 11023 case40lllrlrl case40lllrlrr

theorem case40lllrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) :=
  EmptyBox.join 4 6393 case40lllrll case40lllrlr

theorem case40lllrrlr : EmptyBox (config 22 40) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 2 23265) :=
  EmptyBox.join 29 65520 case40lllrrlrl case40lllrrlrr

theorem case40lllrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 2 23265 case40lllrrll case40lllrrlr

theorem case40lllrrrl : EmptyBox (config 22 40) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) 29 65520) :=
  EmptyBox.join 2 23265 case40lllrrrll case40lllrrrlr

theorem case40lllrrr : EmptyBox (config 22 40) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) 5 11023) :=
  EmptyBox.join 29 65520 case40lllrrrl case40lllrrrr

theorem case40lllrr : EmptyBox (config 22 40) (setLo (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) 4 11023) :=
  EmptyBox.join 5 11023 case40lllrrl case40lllrrr

theorem case40lllr : EmptyBox (config 22 40) (setLo (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 4 11023 case40lllrl case40lllrr

theorem case40lll : EmptyBox (config 22 40) (setHi (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) 20 14060) :=
  EmptyBox.join 20 6202 case40llll case40lllr

theorem case40ll : EmptyBox (config 22 40) (setHi (setHi (seed (config 22 40)) 4 19005) 5 19005) :=
  EmptyBox.join 20 14060 case40lll case40llr

theorem case40l : EmptyBox (config 22 40) (setHi (seed (config 22 40)) 4 19005) :=
  EmptyBox.join 5 19005 case40ll case40lr

theorem case40rlrl : EmptyBox (config 22 40) (setHi (setLo (setHi (setLo (seed (config 22 40)) 4 19005) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 29 76494 case40rlrll case40rlrlr

theorem case40rlr : EmptyBox (config 22 40) (setLo (setHi (setLo (seed (config 22 40)) 4 19005) 5 19005) 29 48790) :=
  EmptyBox.join 5 11023 case40rlrl case40rlrr

theorem case40rl : EmptyBox (config 22 40) (setHi (setLo (seed (config 22 40)) 4 19005) 5 19005) :=
  EmptyBox.join 29 48790 case40rll case40rlr

theorem case40r : EmptyBox (config 22 40) (setLo (seed (config 22 40)) 4 19005) :=
  EmptyBox.join 5 19005 case40rl case40rr

theorem case40 : EmptyBox (config 22 40) (seed (config 22 40)) :=
  EmptyBox.join 4 19005 case40l case40r

theorem done40 : rejects (config 22 40) := EmptyBox.done case40

theorem case48llll : EmptyBox (config 22 48) (setHi (setHi (setHi (setHi (seed (config 22 48)) 4 19005) 29 48790) 5 13763) 4 11023) :=
  EmptyBox.join 2 6881 case48lllll case48llllr

theorem case48lll : EmptyBox (config 22 48) (setHi (setHi (setHi (seed (config 22 48)) 4 19005) 29 48790) 5 13763) :=
  EmptyBox.join 4 11023 case48llll case48lllr

theorem case48ll : EmptyBox (config 22 48) (setHi (setHi (seed (config 22 48)) 4 19005) 29 48790) :=
  EmptyBox.join 5 13763 case48lll case48llr

theorem case48l : EmptyBox (config 22 48) (setHi (seed (config 22 48)) 4 19005) :=
  EmptyBox.join 29 48790 case48ll case48lr

theorem case48 : EmptyBox (config 22 48) (seed (config 22 48)) :=
  EmptyBox.join 4 19005 case48l case48r

theorem done48 : rejects (config 22 48) := EmptyBox.done case48

theorem case52ll : EmptyBox (config 22 52) (setHi (setHi (seed (config 22 52)) 4 19005) 5 16271) :=
  EmptyBox.join 29 48790 case52lll case52llr

theorem case52l : EmptyBox (config 22 52) (setHi (seed (config 22 52)) 4 19005) :=
  EmptyBox.join 5 16271 case52ll case52lr

theorem case52 : EmptyBox (config 22 52) (seed (config 22 52)) :=
  EmptyBox.join 4 19005 case52l case52r

theorem done52 : rejects (config 22 52) := EmptyBox.done case52
