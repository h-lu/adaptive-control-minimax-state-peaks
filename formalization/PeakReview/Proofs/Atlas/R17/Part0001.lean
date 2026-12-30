module

public import PeakReview.Proofs.Atlas.R17.Tests0000
public import PeakReview.Proofs.Atlas.R17.Tests0001

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R17

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllrr : EmptyBox (config 17 0) (setLo (setLo (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) :=
  EmptyBox.join 29 32722 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 17 0) (setLo (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) 5 19005) :=
  EmptyBox.join 29 21086 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 17 0) (setHi (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 5 19005 case00llll case00lllr

theorem case00ll : EmptyBox (config 17 0) (setHi (setHi (seed (config 17 0)) 4 13763) 29 48790) :=
  EmptyBox.join 4 5780 case00lll case00llr

theorem case00l : EmptyBox (config 17 0) (setHi (seed (config 17 0)) 4 13763) :=
  EmptyBox.join 29 48790 case00ll case00lr

theorem case00 : EmptyBox (config 17 0) (seed (config 17 0)) :=
  EmptyBox.join 4 13763 case00l case00r

theorem done00 : rejects (config 17 0) := EmptyBox.done case00

theorem case04llll : EmptyBox (config 17 4) (setHi (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) :=
  EmptyBox.join 5 11023 case04lllll case04llllr

theorem case04lllrl : EmptyBox (config 17 4) (setHi (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) :=
  EmptyBox.join 5 26988 case04lllrll case04lllrlr

theorem case04lllrrl : EmptyBox (config 17 4) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) :=
  EmptyBox.join 2 23265 case04lllrrll case04lllrrlr

theorem case04lllrr : EmptyBox (config 17 4) (setLo (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) :=
  EmptyBox.join 29 32722 case04lllrrl case04lllrrr

theorem case04lllr : EmptyBox (config 17 4) (setLo (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 5 19005) :=
  EmptyBox.join 29 21086 case04lllrl case04lllrr

theorem case04lll : EmptyBox (config 17 4) (setHi (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 5 19005 case04llll case04lllr

theorem case04llrrrrl : EmptyBox (config 17 4) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) 2 23265) :=
  EmptyBox.join 29 32722 case04llrrrrll case04llrrrrlr

theorem case04llrrrr : EmptyBox (config 17 4) (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 3 25887) :=
  EmptyBox.join 2 23265 case04llrrrrl case04llrrrrr

theorem case04llrrr : EmptyBox (config 17 4) (setLo (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) :=
  EmptyBox.join 3 25887 case04llrrrl case04llrrrr

theorem case04llrr : EmptyBox (config 17 4) (setLo (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) 29 21086) :=
  EmptyBox.join 5 19005 case04llrrl case04llrrr

theorem case04llr : EmptyBox (config 17 4) (setLo (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 29 21086 case04llrl case04llrr

theorem case04ll : EmptyBox (config 17 4) (setHi (setHi (seed (config 17 4)) 4 13763) 29 48790) :=
  EmptyBox.join 4 5780 case04lll case04llr

theorem case04l : EmptyBox (config 17 4) (setHi (seed (config 17 4)) 4 13763) :=
  EmptyBox.join 29 48790 case04ll case04lr

theorem case04 : EmptyBox (config 17 4) (seed (config 17 4)) :=
  EmptyBox.join 4 13763 case04l case04r

theorem done04 : rejects (config 17 4) := EmptyBox.done case04

theorem done08 : rejects (config 17 8) := EmptyBox.done case08

theorem case12 : EmptyBox (config 17 12) (seed (config 17 12)) :=
  EmptyBox.join 4 19005 case12l case12r

theorem done12 : rejects (config 17 12) := EmptyBox.done case12

theorem done20 : rejects (config 17 20) := EmptyBox.done case20

theorem case28llrl : EmptyBox (config 17 28) (setHi (setLo (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) 29 48790) :=
  EmptyBox.join 2 9503 case28llrll case28llrlr

theorem case28llr : EmptyBox (config 17 28) (setLo (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 29 48790 case28llrl case28llrr

theorem case28ll : EmptyBox (config 17 28) (setHi (setHi (seed (config 17 28)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case28lll case28llr

theorem case28l : EmptyBox (config 17 28) (setHi (seed (config 17 28)) 4 19005) :=
  EmptyBox.join 5 13763 case28ll case28lr

theorem case28rl : EmptyBox (config 17 28) (setHi (setLo (seed (config 17 28)) 4 19005) 5 13763) :=
  EmptyBox.join 29 48790 case28rll case28rlr

theorem case28r : EmptyBox (config 17 28) (setLo (seed (config 17 28)) 4 19005) :=
  EmptyBox.join 5 13763 case28rl case28rr

theorem case28 : EmptyBox (config 17 28) (seed (config 17 28)) :=
  EmptyBox.join 4 19005 case28l case28r

theorem done28 : rejects (config 17 28) := EmptyBox.done case28

theorem case32lllll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) :=
  EmptyBox.join 2 23265 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 17 32) (setHi (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 5780 case32lllll case32llllr

theorem case32lllrll : EmptyBox (config 17 32) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) :=
  EmptyBox.join 2 23265 case32lllrlll case32lllrllr

theorem case32lllrlrlllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) 3 25887) :=
  EmptyBox.join 5 15653 case32lllrlrlllrl case32lllrlrlllrr

theorem case32lllrlrlll : EmptyBox (config 17 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) 2 24058) :=
  EmptyBox.join 3 25887 case32lllrlrllll case32lllrlrlllr

theorem case32lllrlrll : EmptyBox (config 17 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) 4 2428) :=
  EmptyBox.join 2 24058 case32lllrlrlll case32lllrlrllr

theorem case32lllrlrl : EmptyBox (config 17 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) 29 34372) :=
  EmptyBox.join 4 2428 case32lllrlrll case32lllrlrlr

theorem case32lllrlr : EmptyBox (config 17 32) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) 29 23931) :=
  EmptyBox.join 29 34372 case32lllrlrl case32lllrlrr

theorem case32lllrl : EmptyBox (config 17 32) (setHi (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) 4 5780) :=
  EmptyBox.join 29 23931 case32lllrll case32lllrlr

theorem case32lllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) 5 11023) :=
  EmptyBox.join 4 5780 case32lllrl case32lllrr

theorem case32lll : EmptyBox (config 17 32) (setHi (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) 29 48790) :=
  EmptyBox.join 5 11023 case32llll case32lllr

theorem case32ll : EmptyBox (config 17 32) (setHi (setHi (seed (config 17 32)) 4 13763) 5 19005) :=
  EmptyBox.join 29 48790 case32lll case32llr

theorem case32lrlllrrlll : EmptyBox (config 17 32) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) 2 23265) :=
  EmptyBox.join 4 3352 case32lrlllrrllll case32lrlllrrlllr

theorem case32lrlllrrll : EmptyBox (config 17 32) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) 29 32722) :=
  EmptyBox.join 2 23265 case32lrlllrrlll case32lrlllrrllr

theorem case32lrlllrrl : EmptyBox (config 17 32) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) 5 26988) :=
  EmptyBox.join 29 32722 case32lrlllrrll case32lrlllrrlr

theorem case32lrlllrr : EmptyBox (config 17 32) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) 3 25887) :=
  EmptyBox.join 5 26988 case32lrlllrrl case32lrlllrrr

theorem case32lrlllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) 29 21086) :=
  EmptyBox.join 3 25887 case32lrlllrl case32lrlllrr

theorem case32lrlll : EmptyBox (config 17 32) (setHi (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) :=
  EmptyBox.join 29 21086 case32lrllll case32lrlllr

theorem case32lrllr : EmptyBox (config 17 32) (setLo (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) 4 5780) :=
  EmptyBox.join 29 23199 case32lrllrl case32lrllrr

theorem case32lrll : EmptyBox (config 17 32) (setHi (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) 29 48790) :=
  EmptyBox.join 4 5780 case32lrlll case32lrllr

theorem case32lrl : EmptyBox (config 17 32) (setHi (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) 20 14060) :=
  EmptyBox.join 29 48790 case32lrll case32lrlr

theorem case32lr : EmptyBox (config 17 32) (setLo (setHi (seed (config 17 32)) 4 13763) 5 19005) :=
  EmptyBox.join 20 14060 case32lrl case32lrr

theorem case32l : EmptyBox (config 17 32) (setHi (seed (config 17 32)) 4 13763) :=
  EmptyBox.join 5 19005 case32ll case32lr

theorem case32 : EmptyBox (config 17 32) (seed (config 17 32)) :=
  EmptyBox.join 4 13763 case32l case32r

theorem done32 : rejects (config 17 32) := EmptyBox.done case32

theorem case40 : EmptyBox (config 17 40) (seed (config 17 40)) :=
  EmptyBox.join 4 19005 case40l case40r

theorem done40 : rejects (config 17 40) := EmptyBox.done case40

theorem done48 : rejects (config 17 48) := EmptyBox.done case48

theorem done52 : rejects (config 17 52) := EmptyBox.done case52

theorem case56l : EmptyBox (config 17 56) (setHi (seed (config 17 56)) 4 19005) :=
  EmptyBox.join 5 13763 case56ll case56lr

theorem case56 : EmptyBox (config 17 56) (seed (config 17 56)) :=
  EmptyBox.join 4 19005 case56l case56r

theorem done56 : rejects (config 17 56) := EmptyBox.done case56

theorem done60 : rejects (config 17 60) := EmptyBox.done case60

theorem checked (j : Fin 64) (h : allowed (config 17 j.val)) : rejects (config 17 j.val) := by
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
