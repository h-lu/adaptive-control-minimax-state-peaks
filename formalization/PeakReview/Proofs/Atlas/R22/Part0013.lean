module

public import PeakReview.Proofs.Atlas.R22.Part0011
public import PeakReview.Proofs.Atlas.R22.Tests0012
public import PeakReview.Proofs.Atlas.R22.Tests0013

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R22

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case56llllrl : EmptyBox (config 22 56) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 2 6881) 5 5780) :=
  EmptyBox.join 4 6393 case56llllrll case56llllrlr

theorem case56llllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 2 6881) :=
  EmptyBox.join 5 5780 case56llllrl case56llllrr

theorem case56llll : EmptyBox (config 22 56) (setHi (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) :=
  EmptyBox.join 2 6881 case56lllll case56llllr

theorem case56lllrl : EmptyBox (config 22 56) (setHi (setLo (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) 5 6397) :=
  EmptyBox.join 4 15653 case56lllrll case56lllrlr

theorem case56lllr : EmptyBox (config 22 56) (setLo (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 11023) :=
  EmptyBox.join 5 6397 case56lllrl case56lllrr

theorem case56lll : EmptyBox (config 22 56) (setHi (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) :=
  EmptyBox.join 4 11023 case56llll case56lllr

theorem case56llrl : EmptyBox (config 22 56) (setHi (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) :=
  EmptyBox.join 5 7983 case56llrll case56llrlr

theorem case56llrr : EmptyBox (config 22 56) (setLo (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) 4 26112) :=
  EmptyBox.join 5 7983 case56llrrl case56llrrr

theorem case56llr : EmptyBox (config 22 56) (setLo (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) 4 19005) :=
  EmptyBox.join 4 26112 case56llrl case56llrr

theorem case56ll : EmptyBox (config 22 56) (setHi (setHi (seed (config 22 56)) 29 48790) 5 13763) :=
  EmptyBox.join 4 19005 case56lll case56llr

theorem case56l : EmptyBox (config 22 56) (setHi (seed (config 22 56)) 29 48790) :=
  EmptyBox.join 5 13763 case56ll case56lr

theorem case56rllll : EmptyBox (config 22 56) (setHi (setHi (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) 5 9999) :=
  EmptyBox.join 4 11023 case56rlllll case56rllllr

theorem case56rlll : EmptyBox (config 22 56) (setHi (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) 29 76494) :=
  EmptyBox.join 5 9999 case56rllll case56rlllr

theorem case56rll : EmptyBox (config 22 56) (setHi (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 19005) :=
  EmptyBox.join 29 76494 case56rlll case56rllr

theorem case56rl : EmptyBox (config 22 56) (setHi (setLo (seed (config 22 56)) 29 48790) 4 19005) :=
  EmptyBox.join 5 19005 case56rll case56rlr

theorem case56rrll : EmptyBox (config 22 56) (setHi (setHi (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) 29 76494) :=
  EmptyBox.join 4 26988 case56rrlll case56rrllr

theorem case56rrl : EmptyBox (config 22 56) (setHi (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) 5 15068) :=
  EmptyBox.join 29 76494 case56rrll case56rrlr

theorem case56rr : EmptyBox (config 22 56) (setLo (setLo (seed (config 22 56)) 29 48790) 4 19005) :=
  EmptyBox.join 5 15068 case56rrl case56rrr

theorem case56r : EmptyBox (config 22 56) (setLo (seed (config 22 56)) 29 48790) :=
  EmptyBox.join 4 19005 case56rl case56rr

theorem case56 : EmptyBox (config 22 56) (seed (config 22 56)) :=
  EmptyBox.join 29 48790 case56l case56r

theorem done56 : rejects (config 22 56) := EmptyBox.done case56

theorem case60lllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) 5 5780) :=
  EmptyBox.join 2 6881 case60llllll case60lllllr

theorem case60llll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 5 5780 case60lllll case60llllr

theorem case60lll : EmptyBox (config 22 60) (setHi (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case60llll case60lllr

theorem case60ll : EmptyBox (config 22 60) (setHi (setHi (seed (config 22 60)) 29 48790) 4 19005) :=
  EmptyBox.join 5 13763 case60lll case60llr

theorem case60lrl : EmptyBox (config 22 60) (setHi (setLo (setHi (seed (config 22 60)) 29 48790) 4 19005) 5 15311) :=
  EmptyBox.join 4 26166 case60lrll case60lrlr

theorem case60lr : EmptyBox (config 22 60) (setLo (setHi (seed (config 22 60)) 29 48790) 4 19005) :=
  EmptyBox.join 5 15311 case60lrl case60lrr

theorem case60l : EmptyBox (config 22 60) (setHi (seed (config 22 60)) 29 48790) :=
  EmptyBox.join 4 19005 case60ll case60lr

theorem case60rlllllllllrl : EmptyBox (config 22 60) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) 5 3146) :=
  EmptyBox.join 2 4273 case60rlllllllllrll case60rlllllllllrlr

theorem case60rlllllllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 4 3708) :=
  EmptyBox.join 5 3146 case60rlllllllllrl case60rlllllllllrr

theorem case60rlllllllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) :=
  EmptyBox.join 4 3708 case60rllllllllll case60rlllllllllr

theorem case60rllllllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) :=
  EmptyBox.join 5 5425 case60rlllllllll case60rllllllllr

theorem case60rlllllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) :=
  EmptyBox.join 20 6202 case60rllllllll case60rlllllllr

theorem case60rllllllrlllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) 3 9503) :=
  EmptyBox.join 4 8703 case60rllllllrlllrl case60rllllllrlllrr

theorem case60rllllllrlll : EmptyBox (config 22 60) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) 2 4175) :=
  EmptyBox.join 3 9503 case60rllllllrllll case60rllllllrlllr

theorem case60rllllllrll : EmptyBox (config 22 60) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) 5 5425) :=
  EmptyBox.join 2 4175 case60rllllllrlll case60rllllllrllr

theorem case60rllllllrl : EmptyBox (config 22 60) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) 20 6202) :=
  EmptyBox.join 5 5425 case60rllllllrll case60rllllllrlr

theorem case60rllllllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) 4 6393) :=
  EmptyBox.join 20 6202 case60rllllllrl case60rllllllrr

theorem case60rllllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) 2 7367) :=
  EmptyBox.join 4 6393 case60rlllllll case60rllllllr

theorem case60rlllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 5 9354) :=
  EmptyBox.join 2 7367 case60rllllll case60rlllllr

theorem case60rllll : EmptyBox (config 22 60) (setHi (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) :=
  EmptyBox.join 5 9354 case60rlllll case60rllllr

theorem case60rlllrl : EmptyBox (config 22 60) (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) 20 6202) :=
  EmptyBox.join 5 6774 case60rlllrll case60rlllrlr

theorem case60rlllr : EmptyBox (config 22 60) (setLo (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) 4 11023) :=
  EmptyBox.join 20 6202 case60rlllrl case60rlllrr

theorem case60rlll : EmptyBox (config 22 60) (setHi (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) 20 14060) :=
  EmptyBox.join 4 11023 case60rllll case60rlllr

theorem case60rll : EmptyBox (config 22 60) (setHi (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16128) :=
  EmptyBox.join 20 14060 case60rlll case60rllr

theorem case60rl : EmptyBox (config 22 60) (setHi (setLo (seed (config 22 60)) 29 48790) 4 19005) :=
  EmptyBox.join 5 16128 case60rll case60rlr

theorem case60rrll : EmptyBox (config 22 60) (setHi (setHi (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) 29 76494) :=
  EmptyBox.join 4 26988 case60rrlll case60rrllr

theorem case60rrl : EmptyBox (config 22 60) (setHi (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) 5 16110) :=
  EmptyBox.join 29 76494 case60rrll case60rrlr

theorem case60rr : EmptyBox (config 22 60) (setLo (setLo (seed (config 22 60)) 29 48790) 4 19005) :=
  EmptyBox.join 5 16110 case60rrl case60rrr

theorem case60r : EmptyBox (config 22 60) (setLo (seed (config 22 60)) 29 48790) :=
  EmptyBox.join 4 19005 case60rl case60rr

theorem case60 : EmptyBox (config 22 60) (seed (config 22 60)) :=
  EmptyBox.join 29 48790 case60l case60r

theorem done60 : rejects (config 22 60) := EmptyBox.done case60

theorem checked (j : Fin 64) (h : allowed (config 22 j.val)) : rejects (config 22 j.val) := by
  fin_cases j
  · exact done00
  · contradiction
  · contradiction
  · contradiction
  · exact done04
  · contradiction
  · contradiction
  · contradiction
  · exact done08
  · contradiction
  · contradiction
  · contradiction
  · exact done12
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done20
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done28
  · contradiction
  · contradiction
  · contradiction
  · exact done32
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done40
  · contradiction
  · contradiction
  · contradiction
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
  · contradiction
  · contradiction
  · contradiction
  · exact done60
  · contradiction
  · contradiction
  · contradiction
