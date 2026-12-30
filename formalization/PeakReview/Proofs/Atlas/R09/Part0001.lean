module

public import PeakReview.Proofs.Atlas.R09.Tests0000
public import PeakReview.Proofs.Atlas.R09.Tests0001

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R09

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllr : EmptyBox (config 9 0) (setLo (setHi (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) 5 19005) :=
  EmptyBox.join 29 21086 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 9 0) (setHi (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) 29 48790) :=
  EmptyBox.join 5 19005 case00llll case00lllr

theorem case00ll : EmptyBox (config 9 0) (setHi (setHi (seed (config 9 0)) 4 13763) 20 14060) :=
  EmptyBox.join 29 48790 case00lll case00llr

theorem case00l : EmptyBox (config 9 0) (setHi (seed (config 9 0)) 4 13763) :=
  EmptyBox.join 20 14060 case00ll case00lr

theorem case00 : EmptyBox (config 9 0) (seed (config 9 0)) :=
  EmptyBox.join 4 13763 case00l case00r

theorem done00 : rejects (config 9 0) := EmptyBox.done case00

theorem case04llrl : EmptyBox (config 9 4) (setHi (setLo (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) 20 14060) :=
  EmptyBox.join 2 23265 case04llrll case04llrlr

theorem case04llr : EmptyBox (config 9 4) (setLo (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) 5 19005) :=
  EmptyBox.join 20 14060 case04llrl case04llrr

theorem case04ll : EmptyBox (config 9 4) (setHi (setHi (seed (config 9 4)) 4 13763) 29 48790) :=
  EmptyBox.join 5 19005 case04lll case04llr

theorem case04l : EmptyBox (config 9 4) (setHi (seed (config 9 4)) 4 13763) :=
  EmptyBox.join 29 48790 case04ll case04lr

theorem case04 : EmptyBox (config 9 4) (seed (config 9 4)) :=
  EmptyBox.join 4 13763 case04l case04r

theorem done04 : rejects (config 9 4) := EmptyBox.done case04

theorem done08 : rejects (config 9 8) := EmptyBox.done case08

theorem done12 : rejects (config 9 12) := EmptyBox.done case12

theorem done20 : rejects (config 9 20) := EmptyBox.done case20

theorem case28ll : EmptyBox (config 9 28) (setHi (setHi (seed (config 9 28)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case28lll case28llr

theorem case28l : EmptyBox (config 9 28) (setHi (seed (config 9 28)) 4 19005) :=
  EmptyBox.join 5 13763 case28ll case28lr

theorem case28 : EmptyBox (config 9 28) (seed (config 9 28)) :=
  EmptyBox.join 4 19005 case28l case28r

theorem done28 : rejects (config 9 28) := EmptyBox.done case28

theorem case32llllllrl : EmptyBox (config 9 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) :=
  EmptyBox.join 2 23265 case32llllllrll case32llllllrlr

theorem case32llllllrr : EmptyBox (config 9 32) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) 29 26997) :=
  EmptyBox.join 2 23630 case32llllllrrl case32llllllrrr

theorem case32llllllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) 5 11023) :=
  EmptyBox.join 29 26997 case32llllllrl case32llllllrr

theorem case32llllll : EmptyBox (config 9 32) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) 29 48790) :=
  EmptyBox.join 5 11023 case32lllllll case32llllllr

theorem case32lllll : EmptyBox (config 9 32) (setHi (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) :=
  EmptyBox.join 29 48790 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 9 32) (setHi (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 4 5780 case32lllll case32llllr

theorem case32lllrl : EmptyBox (config 9 32) (setHi (setLo (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) 4 5780) :=
  EmptyBox.join 4 3207 case32lllrll case32lllrlr

theorem case32lllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 20 6202) :=
  EmptyBox.join 4 5780 case32lllrl case32lllrr

theorem case32lll : EmptyBox (config 9 32) (setHi (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) :=
  EmptyBox.join 20 6202 case32llll case32lllr

theorem case32ll : EmptyBox (config 9 32) (setHi (setHi (seed (config 9 32)) 4 13763) 5 19005) :=
  EmptyBox.join 20 14060 case32lll case32llr

theorem case32lrllrllrll : EmptyBox (config 9 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) 29 32722) :=
  EmptyBox.join 4 3087 case32lrllrllrlll case32lrllrllrllr

theorem case32lrllrllrl : EmptyBox (config 9 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) 2 24218) :=
  EmptyBox.join 29 32722 case32lrllrllrll case32lrllrllrlr

theorem case32lrllrllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) 3 25887) :=
  EmptyBox.join 2 24218 case32lrllrllrl case32lrllrllrr

theorem case32lrllrll : EmptyBox (config 9 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) 4 5780) :=
  EmptyBox.join 3 25887 case32lrllrlll case32lrllrllr

theorem case32lrllrl : EmptyBox (config 9 32) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) 5 26988) :=
  EmptyBox.join 4 5780 case32lrllrll case32lrllrlr

theorem case32lrllr : EmptyBox (config 9 32) (setLo (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) 29 21086) :=
  EmptyBox.join 5 26988 case32lrllrl case32lrllrr

theorem case32lrll : EmptyBox (config 9 32) (setHi (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) 29 48790) :=
  EmptyBox.join 29 21086 case32lrlll case32lrllr

theorem case32lrl : EmptyBox (config 9 32) (setHi (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) 20 14060) :=
  EmptyBox.join 29 48790 case32lrll case32lrlr

theorem case32lr : EmptyBox (config 9 32) (setLo (setHi (seed (config 9 32)) 4 13763) 5 19005) :=
  EmptyBox.join 20 14060 case32lrl case32lrr

theorem case32l : EmptyBox (config 9 32) (setHi (seed (config 9 32)) 4 13763) :=
  EmptyBox.join 5 19005 case32ll case32lr

theorem case32 : EmptyBox (config 9 32) (seed (config 9 32)) :=
  EmptyBox.join 4 13763 case32l case32r

theorem done32 : rejects (config 9 32) := EmptyBox.done case32

theorem done40 : rejects (config 9 40) := EmptyBox.done case40

theorem done48 : rejects (config 9 48) := EmptyBox.done case48

theorem done52 : rejects (config 9 52) := EmptyBox.done case52

theorem done56 : rejects (config 9 56) := EmptyBox.done case56

theorem done60 : rejects (config 9 60) := EmptyBox.done case60

theorem checked (j : Fin 64) (h : allowed (config 9 j.val)) : rejects (config 9 j.val) := by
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
