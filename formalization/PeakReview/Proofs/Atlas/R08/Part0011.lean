module

public import PeakReview.Proofs.Atlas.R08.Tests0000
public import PeakReview.Proofs.Atlas.R08.Tests0001
public import PeakReview.Proofs.Atlas.R08.Tests0002
public import PeakReview.Proofs.Atlas.R08.Tests0003
public import PeakReview.Proofs.Atlas.R08.Tests0004
public import PeakReview.Proofs.Atlas.R08.Tests0005
public import PeakReview.Proofs.Atlas.R08.Tests0006
public import PeakReview.Proofs.Atlas.R08.Tests0007
public import PeakReview.Proofs.Atlas.R08.Tests0008
public import PeakReview.Proofs.Atlas.R08.Tests0009
public import PeakReview.Proofs.Atlas.R08.Tests0010
public import PeakReview.Proofs.Atlas.R08.Tests0011

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R08

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00llllrl : EmptyBox (config 8 0) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 2 23265) :=
  EmptyBox.join 5 26988 case00llllrll case00llllrlr

theorem case00llllr : EmptyBox (config 8 0) (setLo (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) :=
  EmptyBox.join 2 23265 case00llllrl case00llllrr

theorem case00llll : EmptyBox (config 8 0) (setHi (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) :=
  EmptyBox.join 5 19005 case00lllll case00llllr

theorem case00lllrrll : EmptyBox (config 8 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) 5 25933) :=
  EmptyBox.join 2 23265 case00lllrrlll case00lllrrllr

theorem case00lllrrl : EmptyBox (config 8 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) 29 32722) :=
  EmptyBox.join 5 25933 case00lllrrll case00lllrrlr

theorem case00lllrr : EmptyBox (config 8 0) (setLo (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) 5 19005) :=
  EmptyBox.join 29 32722 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 8 0) (setLo (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) 29 21086) :=
  EmptyBox.join 5 19005 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 8 0) (setHi (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) 29 48790) :=
  EmptyBox.join 29 21086 case00llll case00lllr

theorem case00ll : EmptyBox (config 8 0) (setHi (setHi (seed (config 8 0)) 4 19005) 4 11023) :=
  EmptyBox.join 29 48790 case00lll case00llr

theorem case00lrrllr : EmptyBox (config 8 0) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26144) :=
  EmptyBox.join 4 14375 case00lrrllrl case00lrrllrr

theorem case00lrrll : EmptyBox (config 8 0) (setHi (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) :=
  EmptyBox.join 5 26144 case00lrrlll case00lrrllr

theorem case00lrrlrrl : EmptyBox (config 8 0) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) 29 32722) :=
  EmptyBox.join 4 14375 case00lrrlrrll case00lrrlrrlr

theorem case00lrrlrr : EmptyBox (config 8 0) (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) 5 26988) :=
  EmptyBox.join 29 32722 case00lrrlrrl case00lrrlrrr

theorem case00lrrlr : EmptyBox (config 8 0) (setLo (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) 29 21086) :=
  EmptyBox.join 5 26988 case00lrrlrl case00lrrlrr

theorem case00lrrl : EmptyBox (config 8 0) (setHi (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) 29 48790) :=
  EmptyBox.join 29 21086 case00lrrll case00lrrlr

theorem case00lrr : EmptyBox (config 8 0) (setLo (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) 5 19005) :=
  EmptyBox.join 29 48790 case00lrrl case00lrrr

theorem case00lr : EmptyBox (config 8 0) (setLo (setHi (seed (config 8 0)) 4 19005) 4 11023) :=
  EmptyBox.join 5 19005 case00lrl case00lrr

theorem case00l : EmptyBox (config 8 0) (setHi (seed (config 8 0)) 4 19005) :=
  EmptyBox.join 4 11023 case00ll case00lr

theorem case00rr : EmptyBox (config 8 0) (setLo (setLo (seed (config 8 0)) 4 19005) 5 19005) :=
  EmptyBox.join 4 24785 case00rrl case00rrr

theorem case00r : EmptyBox (config 8 0) (setLo (seed (config 8 0)) 4 19005) :=
  EmptyBox.join 5 19005 case00rl case00rr

theorem case00 : EmptyBox (config 8 0) (seed (config 8 0)) :=
  EmptyBox.join 4 19005 case00l case00r

theorem done00 : rejects (config 8 0) := EmptyBox.done case00

theorem case01lllllllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) 28 80429) :=
  EmptyBox.join 4 7955 case01lllllllrll case01lllllllrlr

theorem case01lllllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) 2 21585) :=
  EmptyBox.join 28 80429 case01lllllllrl case01lllllllrr

theorem case01lllllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) 20 8286) :=
  EmptyBox.join 2 21585 case01llllllll case01lllllllr

theorem case01llllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 29 70477) :=
  EmptyBox.join 20 8286 case01lllllll case01llllllr

theorem case01lllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) :=
  EmptyBox.join 29 70477 case01llllll case01lllllr

theorem case01llllrlrlllrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) 28 60572) :=
  EmptyBox.join 2 29377 case01llllrlrlllrlrll case01llllrlrlllrlrlr

theorem case01llllrlrlllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) 4 2766) :=
  EmptyBox.join 28 60572 case01llllrlrlllrlrl case01llllrlrlllrlrr

theorem case01llllrlrlllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) 29 47706) :=
  EmptyBox.join 4 2766 case01llllrlrlllrll case01llllrlrlllrlr

theorem case01llllrlrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) 5 14806) :=
  EmptyBox.join 29 47706 case01llllrlrlllrl case01llllrlrlllrr

theorem case01llllrlrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) 29 81510) :=
  EmptyBox.join 5 14806 case01llllrlrllll case01llllrlrlllr

theorem case01llllrlrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) 3 23265) :=
  EmptyBox.join 29 81510 case01llllrlrlll case01llllrlrllr

theorem case01llllrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) 20 6672) :=
  EmptyBox.join 3 23265 case01llllrlrll case01llllrlrlr

theorem case01llllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) 5 9737) :=
  EmptyBox.join 20 6672 case01llllrlrl case01llllrlrr

theorem case01llllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) 4 9357) :=
  EmptyBox.join 5 9737 case01llllrll case01llllrlr

theorem case01llllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 2 25351) :=
  EmptyBox.join 4 9357 case01llllrl case01llllrr

theorem case01llll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) :=
  EmptyBox.join 2 25351 case01lllll case01llllr

theorem case01lllrlllllrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) 20 9242) :=
  EmptyBox.join 2 24041 case01lllrlllllrrlll case01lllrlllllrrllr

theorem case01lllrlllllrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) 3 20376) :=
  EmptyBox.join 20 9242 case01lllrlllllrrll case01lllrlllllrrlr

theorem case01lllrlllllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 2 21896) :=
  EmptyBox.join 3 20376 case01lllrlllllrrl case01lllrlllllrrr

theorem case01lllrlllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) :=
  EmptyBox.join 2 21896 case01lllrlllllrl case01lllrlllllrr

theorem case01lllrlllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) :=
  EmptyBox.join 4 10985 case01lllrllllll case01lllrlllllr

theorem case01lllrllllrrlrllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) 28 45967) :=
  EmptyBox.join 2 24051 case01lllrllllrrlrllrll case01lllrllllrrlrllrlr

theorem case01lllrllllrrlrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) 29 28728) :=
  EmptyBox.join 28 45967 case01lllrllllrrlrllrl case01lllrllllrrlrllrr

theorem case01lllrllllrrlrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) 20 9926) :=
  EmptyBox.join 29 28728 case01lllrllllrrlrlll case01lllrllllrrlrllr

theorem case01lllrllllrrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) :=
  EmptyBox.join 20 9926 case01lllrllllrrlrll case01lllrllllrrlrlr

theorem case01lllrllllrrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) 5 28392) :=
  EmptyBox.join 29 28728 case01lllrllllrrlrrl case01lllrllllrrlrrr

theorem case01lllrllllrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) 2 21896) :=
  EmptyBox.join 5 28392 case01lllrllllrrlrl case01lllrllllrrlrr

theorem case01lllrllllrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) 3 20376) :=
  EmptyBox.join 2 21896 case01lllrllllrrll case01lllrllllrrlr

theorem case01lllrllllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) 4 10985) :=
  EmptyBox.join 3 20376 case01lllrllllrrl case01lllrllllrrr

theorem case01lllrllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) 5 24914) :=
  EmptyBox.join 4 10985 case01lllrllllrl case01lllrllllrr

theorem case01lllrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 3 25889) :=
  EmptyBox.join 5 24914 case01lllrlllll case01lllrllllr

theorem case01lllrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) :=
  EmptyBox.join 3 25889 case01lllrllll case01lllrlllr

theorem case01lllrllrllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) 4 3397) :=
  EmptyBox.join 5 22280 case01lllrllrllllrl case01lllrllrllllrr

theorem case01lllrllrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) :=
  EmptyBox.join 4 3397 case01lllrllrlllll case01lllrllrllllr

theorem case01lllrllrlllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) 2 29273) :=
  EmptyBox.join 4 6371 case01lllrllrlllrl case01lllrllrlllrr

theorem case01lllrllrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) :=
  EmptyBox.join 2 29273 case01lllrllrllll case01lllrllrlllr

theorem case01lllrllrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) 3 23265) :=
  EmptyBox.join 2 29878 case01lllrllrllrl case01lllrllrllrr

theorem case01lllrllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) :=
  EmptyBox.join 3 23265 case01lllrllrlll case01lllrllrllr

theorem case01lllrllrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 5 26232) :=
  EmptyBox.join 3 23265 case01lllrllrlrl case01lllrllrlrr

theorem case01lllrllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) :=
  EmptyBox.join 5 26232 case01lllrllrll case01lllrllrlr

theorem case01lllrllrrlllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) 3 19274) :=
  EmptyBox.join 4 14326 case01lllrllrrllllll case01lllrllrrlllllr

theorem case01lllrllrrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) 20 10137) :=
  EmptyBox.join 3 19274 case01lllrllrrlllll case01lllrllrrllllr

theorem case01lllrllrrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) 2 28777) :=
  EmptyBox.join 20 10137 case01lllrllrrllll case01lllrllrrlllr

theorem case01lllrllrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) :=
  EmptyBox.join 2 28777 case01lllrllrrlll case01lllrllrrllr

theorem case01lllrllrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) 5 26868) :=
  EmptyBox.join 29 28728 case01lllrllrrlrl case01lllrllrrlrr

theorem case01lllrllrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) 3 23265) :=
  EmptyBox.join 5 26868 case01lllrllrrll case01lllrllrrlr

theorem case01lllrllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) 4 10985) :=
  EmptyBox.join 3 23265 case01lllrllrrl case01lllrllrrr

theorem case01lllrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) 2 25887) :=
  EmptyBox.join 4 10985 case01lllrllrl case01lllrllrr

theorem case01lllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) 28 83844) :=
  EmptyBox.join 2 25887 case01lllrlll case01lllrllr

theorem case01lllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) 29 48790) :=
  EmptyBox.join 28 83844 case01lllrll case01lllrlr

theorem case01lllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) 5 19005) :=
  EmptyBox.join 29 48790 case01lllrl case01lllrr

theorem case01lll : EmptyBox (config 8 1) (setHi (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) 20 14230) :=
  EmptyBox.join 5 19005 case01llll case01lllr

theorem case01ll : EmptyBox (config 8 1) (setHi (setHi (seed (config 8 1)) 20 20328) 4 18940) :=
  EmptyBox.join 20 14230 case01lll case01llr

theorem case01lrlrrllllrllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) 2 18109) :=
  EmptyBox.join 5 27261 case01lrlrrllllrllrl case01lrlrrllllrllrr

theorem case01lrlrrllllrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 20463) :=
  EmptyBox.join 2 18109 case01lrlrrllllrlll case01lrlrrllllrllr

theorem case01lrlrrllllrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) :=
  EmptyBox.join 3 20463 case01lrlrrllllrll case01lrlrrllllrlr

theorem case01lrlrrllllrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) 3 19668) :=
  EmptyBox.join 5 28192 case01lrlrrllllrrll case01lrlrrllllrrlr

theorem case01lrlrrllllrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) 2 21814) :=
  EmptyBox.join 3 19668 case01lrlrrllllrrl case01lrlrrllllrrr

theorem case01lrlrrllllr : EmptyBox (config 8 1) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) 20 6090) :=
  EmptyBox.join 2 21814 case01lrlrrllllrl case01lrlrrllllrr

theorem case01lrlrrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) 3 24203) :=
  EmptyBox.join 20 6090 case01lrlrrlllll case01lrlrrllllr

theorem case01lrlrrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) 20 13793) :=
  EmptyBox.join 3 24203 case01lrlrrllll case01lrlrrlllr

theorem case01lrlrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25746) :=
  EmptyBox.join 20 13793 case01lrlrrlll case01lrlrrllr

theorem case01lrlrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) :=
  EmptyBox.join 2 25746 case01lrlrrll case01lrlrrlr

theorem case01lrlrrrllll : EmptyBox (config 8 1) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) 11 19160) :=
  EmptyBox.join 2 20642 case01lrlrrrlllll case01lrlrrrllllr

theorem case01lrlrrrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 3 20088) :=
  EmptyBox.join 11 19160 case01lrlrrrllll case01lrlrrrlllr

theorem case01lrlrrrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) :=
  EmptyBox.join 3 20088 case01lrlrrrlll case01lrlrrrllr

theorem case01lrlrrrlrlll : EmptyBox (config 8 1) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) 4 30118) :=
  EmptyBox.join 2 21183 case01lrlrrrlrllll case01lrlrrrlrlllr

theorem case01lrlrrrlrll : EmptyBox (config 8 1) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) 20 13555) :=
  EmptyBox.join 4 30118 case01lrlrrrlrlll case01lrlrrrlrllr

theorem case01lrlrrrlrl : EmptyBox (config 8 1) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) 29 46301) :=
  EmptyBox.join 20 13555 case01lrlrrrlrll case01lrlrrrlrlr

theorem case01lrlrrrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) 29 29353) :=
  EmptyBox.join 29 46301 case01lrlrrrlrl case01lrlrrrlrr

theorem case01lrlrrrl : EmptyBox (config 8 1) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) 2 25708) :=
  EmptyBox.join 29 29353 case01lrlrrrll case01lrlrrrlr

theorem case01lrlrrr : EmptyBox (config 8 1) (setLo (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) 4 24748) :=
  EmptyBox.join 2 25708 case01lrlrrrl case01lrlrrrr

theorem case01lrlrr : EmptyBox (config 8 1) (setLo (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) 5 23273) :=
  EmptyBox.join 4 24748 case01lrlrrl case01lrlrrr

theorem case01lrlr : EmptyBox (config 8 1) (setLo (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) 5 10161) :=
  EmptyBox.join 5 23273 case01lrlrl case01lrlrr

theorem case01lrl : EmptyBox (config 8 1) (setHi (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) 29 60162) :=
  EmptyBox.join 5 10161 case01lrll case01lrlr

theorem case01lr : EmptyBox (config 8 1) (setLo (setHi (seed (config 8 1)) 20 20328) 4 18940) :=
  EmptyBox.join 29 60162 case01lrl case01lrr

theorem case01l : EmptyBox (config 8 1) (setHi (seed (config 8 1)) 20 20328) :=
  EmptyBox.join 4 18940 case01ll case01lr

theorem case01 : EmptyBox (config 8 1) (seed (config 8 1)) :=
  EmptyBox.join 20 20328 case01l case01r

theorem done01 : rejects (config 8 1) := EmptyBox.done case01

theorem case03llllllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) 5 5789) :=
  EmptyBox.join 2 25887 case03llllllllrl case03llllllllrr

theorem case03llllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) 4 11023) :=
  EmptyBox.join 5 5789 case03lllllllll case03llllllllr

theorem case03lllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) 20 6742) :=
  EmptyBox.join 4 11023 case03llllllll case03lllllllr

theorem case03llllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 29 80473) :=
  EmptyBox.join 20 6742 case03lllllll case03llllllr

theorem case03lllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) :=
  EmptyBox.join 29 80473 case03llllll case03lllllr

theorem case03llllrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 29 66853) :=
  EmptyBox.join 2 20782 case03llllrlllll case03llllrllllr

theorem case03llllrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) :=
  EmptyBox.join 29 66853 case03llllrllll case03llllrlllr

theorem case03llllrllrlllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) 20 6319) :=
  EmptyBox.join 5 14767 case03llllrllrllllll case03llllrllrlllllr

theorem case03llllrllrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) :=
  EmptyBox.join 20 6319 case03llllrllrlllll case03llllrllrllllr

theorem case03llllrllrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) 2 27725) :=
  EmptyBox.join 29 46928 case03llllrllrlllrl case03llllrllrlllrr

theorem case03llllrllrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) 3 23265) :=
  EmptyBox.join 2 27725 case03llllrllrllll case03llllrllrlllr

theorem case03llllrllrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 80434) :=
  EmptyBox.join 3 23265 case03llllrllrlll case03llllrllrllr

theorem case03llllrllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) :=
  EmptyBox.join 29 80434 case03llllrllrll case03llllrllrlr

theorem case03llllrllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) 29 61136) :=
  EmptyBox.join 20 5277 case03llllrllrrll case03llllrllrrlr

theorem case03llllrllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) 4 11023) :=
  EmptyBox.join 29 61136 case03llllrllrrl case03llllrllrrr

theorem case03llllrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) 2 23966) :=
  EmptyBox.join 4 11023 case03llllrllrl case03llllrllrr

theorem case03llllrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) 20 9209) :=
  EmptyBox.join 2 23966 case03llllrlll case03llllrllr

theorem case03llllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) 28 91931) :=
  EmptyBox.join 20 9209 case03llllrll case03llllrlr

theorem case03llllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) 5 10822) :=
  EmptyBox.join 28 91931 case03llllrl case03llllrr

theorem case03llll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 10 22645) :=
  EmptyBox.join 5 10822 case03lllll case03llllr

theorem case03lll : EmptyBox (config 8 3) (setHi (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) :=
  EmptyBox.join 10 22645 case03llll case03lllr

theorem case03ll : EmptyBox (config 8 3) (setHi (setHi (seed (config 8 3)) 20 20204) 5 19005) :=
  EmptyBox.join 4 19005 case03lll case03llr

theorem case03lrllllllrrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) 29 28728) :=
  EmptyBox.join 5 21487 case03lrllllllrrlllrl case03lrllllllrrlllrr

theorem case03lrllllllrrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) :=
  EmptyBox.join 29 28728 case03lrllllllrrllll case03lrllllllrrlllr

theorem case03lrllllllrrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) 2 24041) :=
  EmptyBox.join 4 14949 case03lrllllllrrllrl case03lrllllllrrllrr

theorem case03lrllllllrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) 20 9261) :=
  EmptyBox.join 2 24041 case03lrllllllrrlll case03lrllllllrrllr

theorem case03lrllllllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) 3 20364) :=
  EmptyBox.join 20 9261 case03lrllllllrrll case03lrllllllrrlr

theorem case03lrllllllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 2 21896) :=
  EmptyBox.join 3 20364 case03lrllllllrrl case03lrllllllrrr

theorem case03lrllllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) :=
  EmptyBox.join 2 21896 case03lrllllllrl case03lrllllllrr

theorem case03lrllllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) :=
  EmptyBox.join 4 11023 case03lrlllllll case03lrllllllr

theorem case03lrlllllrrllrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) 2 21896) :=
  EmptyBox.join 2 24040 case03lrlllllrrllrlrl case03lrlllllrrllrlrr

theorem case03lrlllllrrllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) 3 21788) :=
  EmptyBox.join 2 21896 case03lrlllllrrllrll case03lrlllllrrllrlr

theorem case03lrlllllrrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) 29 28728) :=
  EmptyBox.join 3 21788 case03lrlllllrrllrl case03lrlllllrrllrr

theorem case03lrlllllrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) :=
  EmptyBox.join 29 28728 case03lrlllllrrlll case03lrlllllrrllr

theorem case03lrlllllrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) 5 28466) :=
  EmptyBox.join 29 28728 case03lrlllllrrlrl case03lrlllllrrlrr

theorem case03lrlllllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) 20 11585) :=
  EmptyBox.join 5 28466 case03lrlllllrrll case03lrlllllrrlr

theorem case03lrlllllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) 4 11023) :=
  EmptyBox.join 20 11585 case03lrlllllrrl case03lrlllllrrr

theorem case03lrlllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) 5 24915) :=
  EmptyBox.join 4 11023 case03lrlllllrl case03lrlllllrr

theorem case03lrlllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 3 25861) :=
  EmptyBox.join 5 24915 case03lrllllll case03lrlllllr

theorem case03lrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) :=
  EmptyBox.join 3 25861 case03lrlllll case03lrllllr

theorem case03lrlllrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 5 26234) :=
  EmptyBox.join 3 23265 case03lrlllrlll case03lrlllrllr

theorem case03lrlllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) :=
  EmptyBox.join 5 26234 case03lrlllrll case03lrlllrlr

theorem case03lrlllrrlllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) 29 28728) :=
  EmptyBox.join 4 14357 case03lrlllrrlllllrl case03lrlllrrlllllrr

theorem case03lrlllrrlllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) 2 28777) :=
  EmptyBox.join 29 28728 case03lrlllrrllllll case03lrlllrrlllllr

theorem case03lrlllrrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) 5 26988) :=
  EmptyBox.join 2 28777 case03lrlllrrlllll case03lrlllrrllllr

theorem case03lrlllrrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) 3 21163) :=
  EmptyBox.join 5 26988 case03lrlllrrllll case03lrlllrrlllr

theorem case03lrlllrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) 20 13061) :=
  EmptyBox.join 3 21163 case03lrlllrrlll case03lrlllrrllr

theorem case03lrlllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) 3 27763) :=
  EmptyBox.join 20 13061 case03lrlllrrll case03lrlllrrlr

theorem case03lrlllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) 4 10991) :=
  EmptyBox.join 3 27763 case03lrlllrrl case03lrlllrrr

theorem case03lrlllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) 2 25887) :=
  EmptyBox.join 4 10991 case03lrlllrl case03lrlllrr

theorem case03lrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) 28 84527) :=
  EmptyBox.join 2 25887 case03lrllll case03lrlllr

theorem case03lrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 48790) :=
  EmptyBox.join 28 84527 case03lrlll case03lrllr

theorem case03lrl : EmptyBox (config 8 3) (setHi (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) :=
  EmptyBox.join 29 48790 case03lrll case03lrlr

theorem case03lrrllllrrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) :=
  EmptyBox.join 5 28445 case03lrrllllrrllll case03lrrllllrrlllr

theorem case03lrrllllrrllrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 5 28524) :=
  EmptyBox.join 29 32513 case03lrrllllrrllrlrl case03lrrllllrrllrlrr

theorem case03lrrllllrrllrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) :=
  EmptyBox.join 5 28524 case03lrrllllrrllrll case03lrrllllrrllrlr

theorem case03lrrllllrrllrrr : EmptyBox (config 8 3) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) 20 4435) :=
  EmptyBox.join 5 29045 case03lrrllllrrllrrrl case03lrrllllrrllrrrr

theorem case03lrrllllrrllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) 2 23583) :=
  EmptyBox.join 20 4435 case03lrrllllrrllrrl case03lrrllllrrllrrr

theorem case03lrrllllrrllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) 2 21592) :=
  EmptyBox.join 2 23583 case03lrrllllrrllrl case03lrrllllrrllrr

theorem case03lrrllllrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) 3 20783) :=
  EmptyBox.join 2 21592 case03lrrllllrrlll case03lrrllllrrllr

theorem case03lrrllllrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) 29 39730) :=
  EmptyBox.join 3 20783 case03lrrllllrrll case03lrrllllrrlr

theorem case03lrrllllrr : EmptyBox (config 8 3) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) 5 25314) :=
  EmptyBox.join 29 39730 case03lrrllllrrl case03lrrllllrrr

theorem case03lrrllllr : EmptyBox (config 8 3) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) 29 27287) :=
  EmptyBox.join 5 25314 case03lrrllllrl case03lrrllllrr

theorem case03lrrllll : EmptyBox (config 8 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) 20 13892) :=
  EmptyBox.join 29 27287 case03lrrlllll case03lrrllllr

theorem case03lrrlll : EmptyBox (config 8 3) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25364) :=
  EmptyBox.join 20 13892 case03lrrllll case03lrrlllr

theorem case03lrrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) :=
  EmptyBox.join 2 25364 case03lrrlll case03lrrllr

theorem case03lrrlrll : EmptyBox (config 8 3) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) 20 8783) :=
  EmptyBox.join 29 29959 case03lrrlrlll case03lrrlrllr

theorem case03lrrlrl : EmptyBox (config 8 3) (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) 2 25459) :=
  EmptyBox.join 20 8783 case03lrrlrll case03lrrlrlr

theorem case03lrrlr : EmptyBox (config 8 3) (setLo (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) 4 25311) :=
  EmptyBox.join 2 25459 case03lrrlrl case03lrrlrr

theorem case03lrrl : EmptyBox (config 8 3) (setHi (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) 29 56914) :=
  EmptyBox.join 4 25311 case03lrrll case03lrrlr

theorem case03lrr : EmptyBox (config 8 3) (setLo (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) 4 19005) :=
  EmptyBox.join 29 56914 case03lrrl case03lrrr

theorem case03lr : EmptyBox (config 8 3) (setLo (setHi (seed (config 8 3)) 20 20204) 5 19005) :=
  EmptyBox.join 4 19005 case03lrl case03lrr

theorem case03l : EmptyBox (config 8 3) (setHi (seed (config 8 3)) 20 20204) :=
  EmptyBox.join 5 19005 case03ll case03lr

theorem case03 : EmptyBox (config 8 3) (seed (config 8 3)) :=
  EmptyBox.join 20 20204 case03l case03r

theorem done03 : rejects (config 8 3) := EmptyBox.done case03

theorem case04llllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 5 11023) :=
  EmptyBox.join 4 5836 case04llllllrl case04llllllrr

theorem case04llllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) :=
  EmptyBox.join 5 11023 case04lllllll case04llllllr

theorem case04lllllrlrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) 2 23829) :=
  EmptyBox.join 5 23635 case04lllllrlrlllrll case04lllllrlrlllrlr

theorem case04lllllrlrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) 4 8621) :=
  EmptyBox.join 2 23829 case04lllllrlrlllrl case04lllllrlrlllrr

theorem case04lllllrlrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) 28 94327) :=
  EmptyBox.join 4 8621 case04lllllrlrllll case04lllllrlrlllr

theorem case04lllllrlrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) 5 26988) :=
  EmptyBox.join 28 94327 case04lllllrlrlll case04lllllrlrllr

theorem case04lllllrlrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) 2 27391) :=
  EmptyBox.join 5 26988 case04lllllrlrll case04lllllrlrlr

theorem case04lllllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 4 5956) :=
  EmptyBox.join 2 27391 case04lllllrlrl case04lllllrlrr

theorem case04lllllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) :=
  EmptyBox.join 4 5956 case04lllllrll case04lllllrlr

theorem case04lllllrrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) 3 21814) :=
  EmptyBox.join 5 26988 case04lllllrrlllrl case04lllllrrlllrr

theorem case04lllllrrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) 2 21429) :=
  EmptyBox.join 3 21814 case04lllllrrllll case04lllllrrlllr

theorem case04lllllrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) 28 90306) :=
  EmptyBox.join 2 21429 case04lllllrrlll case04lllllrrllr

theorem case04lllllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) 2 27630) :=
  EmptyBox.join 28 90306 case04lllllrrll case04lllllrrlr

theorem case04lllllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) 20 8587) :=
  EmptyBox.join 2 27630 case04lllllrrl case04lllllrrr

theorem case04lllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) 5 19005) :=
  EmptyBox.join 20 8587 case04lllllrl case04lllllrr

theorem case04lllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 29 29317) :=
  EmptyBox.join 5 19005 case04llllll case04lllllr

theorem case04llll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) :=
  EmptyBox.join 29 29317 case04lllll case04llllr

theorem case04lllrrllllllrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) 29 21665) :=
  EmptyBox.join 4 12688 case04lllrrllllllrrrl case04lllrrllllllrrrr

theorem case04lllrrllllllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) 29 15511) :=
  EmptyBox.join 29 21665 case04lllrrllllllrrl case04lllrrllllllrrr

theorem case04lllrrllllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 5 23635) :=
  EmptyBox.join 29 15511 case04lllrrllllllrl case04lllrrllllllrr

theorem case04lllrrllllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) :=
  EmptyBox.join 5 23635 case04lllrrlllllll case04lllrrllllllr

theorem case04lllrrlllllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) 5 22624) :=
  EmptyBox.join 4 16538 case04lllrrlllllrlrl case04lllrrlllllrlrr

theorem case04lllrrlllllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) 3 26731) :=
  EmptyBox.join 5 22624 case04lllrrlllllrll case04lllrrlllllrlr

theorem case04lllrrlllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) 4 14751) :=
  EmptyBox.join 3 26731 case04lllrrlllllrl case04lllrrlllllrr

theorem case04lllrrlllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 20 12565) :=
  EmptyBox.join 4 14751 case04lllrrllllll case04lllrrlllllr

theorem case04lllrrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) :=
  EmptyBox.join 20 12565 case04lllrrlllll case04lllrrllllr

theorem case04lllrrlllrrllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) 5 30340) :=
  EmptyBox.join 4 12646 case04lllrrlllrrllrll case04lllrrlllrrllrlr

theorem case04lllrrlllrrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) 29 21091) :=
  EmptyBox.join 5 30340 case04lllrrlllrrllrl case04lllrrlllrrllrr

theorem case04lllrrlllrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13693) :=
  EmptyBox.join 29 21091 case04lllrrlllrrlll case04lllrrlllrrllr

theorem case04lllrrlllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) :=
  EmptyBox.join 20 13693 case04lllrrlllrrll case04lllrrlllrrlr

theorem case04lllrrlllrrrlllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) 2 20755) :=
  EmptyBox.join 5 30112 case04lllrrlllrrrlllrlll case04lllrrlllrrrlllrllr

theorem case04lllrrlllrrrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) 3 27017) :=
  EmptyBox.join 2 20755 case04lllrrlllrrrlllrll case04lllrrlllrrrlllrlr

theorem case04lllrrlllrrrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) 4 16557) :=
  EmptyBox.join 3 27017 case04lllrrlllrrrlllrl case04lllrrlllrrrlllrr

theorem case04lllrrlllrrrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 19 8219) :=
  EmptyBox.join 4 16557 case04lllrrlllrrrllll case04lllrrlllrrrlllr

theorem case04lllrrlllrrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) :=
  EmptyBox.join 19 8219 case04lllrrlllrrrlll case04lllrrlllrrrllr

theorem case04lllrrlllrrrlrlllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) 20 6016) 2 20348) :=
  EmptyBox.join 5 28875 case04lllrrlllrrrlrlllrrll case04lllrrlllrrrlrlllrrlr

theorem case04lllrrlllrrrlrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) 20 6016) :=
  EmptyBox.join 2 20348 case04lllrrlllrrrlrlllrrl case04lllrrlllrrrlrlllrrr

theorem case04lllrrlllrrrlrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 3 19837) :=
  EmptyBox.join 20 6016 case04lllrrlllrrrlrlllrl case04lllrrlllrrrlrlllrr

theorem case04lllrrlllrrrlrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) :=
  EmptyBox.join 3 19837 case04lllrrlllrrrlrllll case04lllrrlllrrrlrlllr

theorem case04lllrrlllrrrlrllrrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 20 6016) 1 25169) 2 19741) 5 28736) 4 17585) :=
  EmptyBox.join 3 22714 case04lllrrlllrrrlrllrrllrrl case04lllrrlllrrrlrllrrllrrr

theorem case04lllrrlllrrrlrllrrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 20 6016) 1 25169) 2 19741) 5 28736) :=
  EmptyBox.join 4 17585 case04lllrrlllrrrlrllrrllrl case04lllrrlllrrrlrllrrllrr

theorem case04lllrrlllrrrlrllrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 20 6016) 1 25169) 2 19741) :=
  EmptyBox.join 5 28736 case04lllrrlllrrrlrllrrlll case04lllrrlllrrrlrllrrllr

theorem case04lllrrlllrrrlrllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 20 6016) 1 25169) :=
  EmptyBox.join 2 19741 case04lllrrlllrrrlrllrrll case04lllrrlllrrrlrllrrlr

theorem case04lllrrlllrrrlrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) 20 6016) :=
  EmptyBox.join 1 25169 case04lllrrlllrrrlrllrrl case04lllrrlllrrrlrllrrr

theorem case04lllrrlllrrrlrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) 4 16557) :=
  EmptyBox.join 20 6016 case04lllrrlllrrrlrllrl case04lllrrlllrrrlrllrr

theorem case04lllrrlllrrrlrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 3 27632) :=
  EmptyBox.join 4 16557 case04lllrrlllrrrlrlll case04lllrrlllrrrlrllr

theorem case04lllrrlllrrrlrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) :=
  EmptyBox.join 3 27632 case04lllrrlllrrrlrll case04lllrrlllrrrlrlr

theorem case04lllrrlllrrrlrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 4 16557) :=
  EmptyBox.join 29 24466 case04lllrrlllrrrlrrll case04lllrrlllrrrlrrlr

theorem case04lllrrlllrrrlrrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 4 16557) 3 27250) 29 24419) :=
  EmptyBox.join 4 17585 case04lllrrlllrrrlrrrlll case04lllrrlllrrrlrrrllr

theorem case04lllrrlllrrrlrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 4 16557) 3 27250) :=
  EmptyBox.join 29 24419 case04lllrrlllrrrlrrrll case04lllrrlllrrrlrrrlr

theorem case04lllrrlllrrrlrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) 4 16557) :=
  EmptyBox.join 3 27250 case04lllrrlllrrrlrrrl case04lllrrlllrrrlrrrr

theorem case04lllrrlllrrrlrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) 5 30340) :=
  EmptyBox.join 4 16557 case04lllrrlllrrrlrrl case04lllrrlllrrrlrrr

theorem case04lllrrlllrrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) 29 20872) :=
  EmptyBox.join 5 30340 case04lllrrlllrrrlrl case04lllrrlllrrrlrr

theorem case04lllrrlllrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) 20 13617) :=
  EmptyBox.join 29 20872 case04lllrrlllrrrll case04lllrrlllrrrlr

theorem case04lllrrlllrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) 4 14784) :=
  EmptyBox.join 20 13617 case04lllrrlllrrrl case04lllrrlllrrrr

theorem case04lllrrlllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) 29 13680) :=
  EmptyBox.join 4 14784 case04lllrrlllrrl case04lllrrlllrrr

theorem case04lllrrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) 5 26988) :=
  EmptyBox.join 29 13680 case04lllrrlllrl case04lllrrlllrr

theorem case04lllrrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) 28 82367) :=
  EmptyBox.join 5 26988 case04lllrrllll case04lllrrlllr

theorem case04lllrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 2 24371) :=
  EmptyBox.join 28 82367 case04lllrrlll case04lllrrllr

theorem case04lllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) :=
  EmptyBox.join 2 24371 case04lllrrll case04lllrrlr

theorem case04lllrrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 29 49349) 20 12936) :=
  EmptyBox.join 5 26847 case04lllrrrlll case04lllrrrllr

theorem case04lllrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) 29 49349) :=
  EmptyBox.join 20 12936 case04lllrrrll case04lllrrrlr

theorem case04lllrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) 29 29317) :=
  EmptyBox.join 29 49349 case04lllrrrl case04lllrrrr

theorem case04lllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) 5 19005) :=
  EmptyBox.join 29 29317 case04lllrrl case04lllrrr

theorem case04lllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) 4 11023) :=
  EmptyBox.join 5 19005 case04lllrl case04lllrr

theorem case04lll : EmptyBox (config 8 4) (setHi (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) 20 19739) :=
  EmptyBox.join 4 11023 case04llll case04lllr

theorem case04ll : EmptyBox (config 8 4) (setHi (setHi (seed (config 8 4)) 29 68388) 4 19005) :=
  EmptyBox.join 20 19739 case04lll case04llr

theorem case04lrrllllrrlrlrllrllrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) 3 22559) 3 18999) 4 20025) 28 22014) :=
  EmptyBox.join 5 31622 case04lrrllllrrlrlrllrllrlrl case04lrrllllrrlrlrllrllrlrr

theorem case04lrrllllrrlrlrllrllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) 3 22559) 3 18999) 4 20025) :=
  EmptyBox.join 28 22014 case04lrrllllrrlrlrllrllrll case04lrrllllrrlrlrllrllrlr

theorem case04lrrllllrrlrlrllrllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) 3 22559) 3 18999) 4 20025) :=
  EmptyBox.join 5 31609 case04lrrllllrrlrlrllrllrrl case04lrrllllrrlrlrllrllrrr

theorem case04lrrllllrrlrlrllrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) 3 22559) 3 18999) :=
  EmptyBox.join 4 20025 case04lrrllllrrlrlrllrllrl case04lrrllllrrlrlrllrllrr

theorem case04lrrllllrrlrlrllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) 3 22559) :=
  EmptyBox.join 3 18999 case04lrrllllrrlrlrllrlll case04lrrllllrrlrlrllrllr

theorem case04lrrllllrrlrlrllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) 1 24292) :=
  EmptyBox.join 3 22559 case04lrrllllrrlrlrllrll case04lrrllllrrlrlrllrlr

theorem case04lrrllllrrlrlrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) 5 30617) :=
  EmptyBox.join 1 24292 case04lrrllllrrlrlrllrl case04lrrllllrrlrlrllrr

theorem case04lrrllllrrlrlrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) 28 59246) :=
  EmptyBox.join 5 30617 case04lrrllllrrlrlrlll case04lrrllllrrlrlrllr

theorem case04lrrllllrrlrlrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) 2 19684) :=
  EmptyBox.join 28 59246 case04lrrllllrrlrlrll case04lrrllllrrlrlrlr

theorem case04lrrllllrrlrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) 20 5954) :=
  EmptyBox.join 2 19684 case04lrrllllrrlrlrl case04lrrllllrrlrlrr

theorem case04lrrllllrrlrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) 20 11636) :=
  EmptyBox.join 20 5954 case04lrrllllrrlrll case04lrrllllrrlrlr

theorem case04lrrllllrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 29 17434) :=
  EmptyBox.join 20 11636 case04lrrllllrrlrl case04lrrllllrrlrr

theorem case04lrrllllrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) :=
  EmptyBox.join 29 17434 case04lrrllllrrll case04lrrllllrrlr

theorem case04lrrllllrrrlrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 20 11963) 5 30767) 20 5321) 29 9668) 28 53750) :=
  EmptyBox.join 4 22841 case04lrrllllrrrlrrrll case04lrrllllrrrlrrrlr

theorem case04lrrllllrrrlrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 20 11963) 5 30767) 20 5321) 29 9668) :=
  EmptyBox.join 28 53750 case04lrrllllrrrlrrrl case04lrrllllrrrlrrrr

theorem case04lrrllllrrrlrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 20 11963) 5 30767) 20 5321) :=
  EmptyBox.join 29 9668 case04lrrllllrrrlrrl case04lrrllllrrrlrrr

theorem case04lrrllllrrrlr : EmptyBox (config 8 4) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 20 11963) 5 30767) :=
  EmptyBox.join 20 5321 case04lrrllllrrrlrl case04lrrllllrrrlrr

theorem case04lrrllllrrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) 20 11963) :=
  EmptyBox.join 5 30767 case04lrrllllrrrll case04lrrllllrrrlr

theorem case04lrrllllrrr : EmptyBox (config 8 4) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) 4 21433) :=
  EmptyBox.join 20 11963 case04lrrllllrrrl case04lrrllllrrrr

theorem case04lrrllllrr : EmptyBox (config 8 4) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) 5 28595) :=
  EmptyBox.join 4 21433 case04lrrllllrrl case04lrrllllrrr

theorem case04lrrllllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) 5 23990) :=
  EmptyBox.join 5 28595 case04lrrllllrl case04lrrllllrr

theorem case04lrrllll : EmptyBox (config 8 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 4 24785) :=
  EmptyBox.join 5 23990 case04lrrlllll case04lrrllllr

theorem case04lrrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) :=
  EmptyBox.join 4 24785 case04lrrllll case04lrrlllr

theorem case04lrrllrlllrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) 2 20369) 5 28454) :=
  EmptyBox.join 4 21779 case04lrrllrlllrllrl case04lrrllrlllrllrr

theorem case04lrrllrlllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) 2 20369) :=
  EmptyBox.join 5 28454 case04lrrllrlllrlll case04lrrllrlllrllr

theorem case04lrrllrlllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) 1 24087) :=
  EmptyBox.join 2 20369 case04lrrllrlllrll case04lrrllrlllrlr

theorem case04lrrllrlllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) 5 23990) :=
  EmptyBox.join 1 24087 case04lrrllrlllrl case04lrrllrlllrr

theorem case04lrrllrlll : EmptyBox (config 8 4) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) 4 24785) :=
  EmptyBox.join 5 23990 case04lrrllrllll case04lrrllrlllr

theorem case04lrrllrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) 29 48074) :=
  EmptyBox.join 4 24785 case04lrrllrlll case04lrrllrllr

theorem case04lrrllrl : EmptyBox (config 8 4) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) 20 11588) :=
  EmptyBox.join 29 48074 case04lrrllrll case04lrrllrlr

theorem case04lrrllr : EmptyBox (config 8 4) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) 29 29317) :=
  EmptyBox.join 20 11588 case04lrrllrl case04lrrllrr

theorem case04lrrll : EmptyBox (config 8 4) (setHi (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) 20 16786) :=
  EmptyBox.join 29 29317 case04lrrlll case04lrrllr

theorem case04lrrl : EmptyBox (config 8 4) (setHi (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) 3 27031) :=
  EmptyBox.join 20 16786 case04lrrll case04lrrlr

theorem case04lrr : EmptyBox (config 8 4) (setLo (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) 5 11867) :=
  EmptyBox.join 3 27031 case04lrrl case04lrrr

theorem case04lr : EmptyBox (config 8 4) (setLo (setHi (seed (config 8 4)) 29 68388) 4 19005) :=
  EmptyBox.join 5 11867 case04lrl case04lrr

theorem case04l : EmptyBox (config 8 4) (setHi (seed (config 8 4)) 29 68388) :=
  EmptyBox.join 4 19005 case04ll case04lr

theorem case04 : EmptyBox (config 8 4) (seed (config 8 4)) :=
  EmptyBox.join 29 68388 case04l case04r

theorem done04 : rejects (config 8 4) := EmptyBox.done case04

theorem case06lllllllrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) 5 11023) :=
  EmptyBox.join 4 9876 case06lllllllrllrl case06lllllllrllrr

theorem case06lllllllrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) 19 7227) :=
  EmptyBox.join 5 11023 case06lllllllrlll case06lllllllrllr

theorem case06lllllllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) 29 31348) :=
  EmptyBox.join 19 7227 case06lllllllrll case06lllllllrlr

theorem case06lllllllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) 4 6702) :=
  EmptyBox.join 29 31348 case06lllllllrl case06lllllllrr

theorem case06lllllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) 20 8352) :=
  EmptyBox.join 4 6702 case06llllllll case06lllllllr

theorem case06llllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 3 25571) :=
  EmptyBox.join 20 8352 case06lllllll case06llllllr

theorem case06lllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) :=
  EmptyBox.join 3 25571 case06llllll case06lllllr

theorem case06llllrlrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) :=
  EmptyBox.join 5 23635 case06llllrlrllll case06llllrlrlllr

theorem case06llllrlrllrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) :=
  EmptyBox.join 3 25311 case06llllrlrllrlll case06llllrlrllrllr

theorem case06llllrlrllrlrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) 29 18612) :=
  EmptyBox.join 29 23961 case06llllrlrllrlrrl case06llllrlrllrlrrr

theorem case06llllrlrllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) 5 23635) :=
  EmptyBox.join 29 18612 case06llllrlrllrlrl case06llllrlrllrlrr

theorem case06llllrlrllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) 2 23441) :=
  EmptyBox.join 5 23635 case06llllrlrllrll case06llllrlrllrlr

theorem case06llllrlrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 4 9954) :=
  EmptyBox.join 2 23441 case06llllrlrllrl case06llllrlrllrr

theorem case06llllrlrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) :=
  EmptyBox.join 4 9954 case06llllrlrlll case06llllrlrllr

theorem case06llllrlrlrrrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) 28 89749) :=
  EmptyBox.join 4 11618 case06llllrlrlrrrlrll case06llllrlrlrrrlrlr

theorem case06llllrlrlrrrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) 3 21528) :=
  EmptyBox.join 28 89749 case06llllrlrlrrrlrl case06llllrlrlrrrlrr

theorem case06llllrlrlrrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) 29 22306) :=
  EmptyBox.join 3 21528 case06llllrlrlrrrll case06llllrlrlrrrlr

theorem case06llllrlrlrrr : EmptyBox (config 8 6) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) 4 9705) :=
  EmptyBox.join 29 22306 case06llllrlrlrrrl case06llllrlrlrrrr

theorem case06llllrlrlrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) 29 15758) :=
  EmptyBox.join 4 9705 case06llllrlrlrrl case06llllrlrlrrr

theorem case06llllrlrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) 5 26988) :=
  EmptyBox.join 29 15758 case06llllrlrlrl case06llllrlrlrr

theorem case06llllrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) 2 27422) :=
  EmptyBox.join 5 26988 case06llllrlrll case06llllrlrlr

theorem case06llllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) 4 6232) :=
  EmptyBox.join 2 27422 case06llllrlrl case06llllrlrr

theorem case06llllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) 29 31348) :=
  EmptyBox.join 4 6232 case06llllrll case06llllrlr

theorem case06llllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) 5 19005) :=
  EmptyBox.join 29 31348 case06llllrl case06llllrr

theorem case06llll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 20 14413) :=
  EmptyBox.join 5 19005 case06lllll case06llllr

theorem case06lll : EmptyBox (config 8 6) (setHi (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) :=
  EmptyBox.join 20 14413 case06llll case06lllr

theorem case06llrlllrllllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) 5 23254) :=
  EmptyBox.join 20 4080 case06llrlllrlllllll case06llrlllrllllllr

theorem case06llrlllrlllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) 20 9007) :=
  EmptyBox.join 5 23254 case06llrlllrllllll case06llrlllrlllllr

theorem case06llrlllrllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 3 23074) :=
  EmptyBox.join 20 9007 case06llrlllrlllll case06llrlllrllllr

theorem case06llrlllrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) :=
  EmptyBox.join 3 23074 case06llrlllrllll case06llrlllrlllr

theorem case06llrlllrllrllll : EmptyBox (config 8 6) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) 4 19875) :=
  EmptyBox.join 29 23687 case06llrlllrllrlllll case06llrlllrllrllllr

theorem case06llrlllrllrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) 3 24004) :=
  EmptyBox.join 4 19875 case06llrlllrllrllll case06llrlllrllrlllr

theorem case06llrlllrllrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) 20 9633) :=
  EmptyBox.join 3 24004 case06llrlllrllrlll case06llrlllrllrllr

theorem case06llrlllrllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 1 27118) :=
  EmptyBox.join 20 9633 case06llrlllrllrll case06llrlllrllrlr

theorem case06llrlllrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) :=
  EmptyBox.join 1 27118 case06llrlllrllrl case06llrlllrllrr

theorem case06llrlllrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) :=
  EmptyBox.join 4 17814 case06llrlllrlll case06llrlllrllr

theorem case06llrlllrlrlrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 20954) 29 28994) 28 73272) :=
  EmptyBox.join 5 30340 case06llrlllrlrlrlll case06llrlllrlrlrllr

theorem case06llrlllrlrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 20954) 29 28994) :=
  EmptyBox.join 28 73272 case06llrlllrlrlrll case06llrlllrlrlrlr

theorem case06llrlllrlrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 20954) :=
  EmptyBox.join 29 28994 case06llrlllrlrlrl case06llrlllrlrlrr

theorem case06llrlllrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) :=
  EmptyBox.join 29 20954 case06llrlllrlrll case06llrlllrlrlr

theorem case06llrlllrlrrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 1 27118) 28 62008) :=
  EmptyBox.join 5 30004 case06llrlllrlrrllll case06llrlllrlrrlllr

theorem case06llrlllrlrrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 1 27118) :=
  EmptyBox.join 28 62008 case06llrlllrlrrlll case06llrlllrlrrllr

theorem case06llrlllrlrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) :=
  EmptyBox.join 1 27118 case06llrlllrlrrll case06llrlllrlrrlr

theorem case06llrlllrlrrrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) 1 27118) 5 30012) :=
  EmptyBox.join 4 19875 case06llrlllrlrrrllll case06llrlllrlrrrlllr

theorem case06llrlllrlrrrllrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) 1 27118) 5 30012) 4 19875) 3 23731) :=
  EmptyBox.join 29 26582 case06llrlllrlrrrllrrll case06llrlllrlrrrllrrlr

theorem case06llrlllrlrrrllrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) 1 27118) 5 30012) 4 19875) :=
  EmptyBox.join 3 23731 case06llrlllrlrrrllrrl case06llrlllrlrrrllrrr

theorem case06llrlllrlrrrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) 1 27118) 5 30012) :=
  EmptyBox.join 4 19875 case06llrlllrlrrrllrl case06llrlllrlrrrllrr

theorem case06llrlllrlrrrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) 1 27118) :=
  EmptyBox.join 5 30012 case06llrlllrlrrrlll case06llrlllrlrrrllr

theorem case06llrlllrlrrrl : EmptyBox (config 8 6) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) 29 30580) :=
  EmptyBox.join 1 27118 case06llrlllrlrrrll case06llrlllrlrrrlr

theorem case06llrlllrlrrr : EmptyBox (config 8 6) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) 29 23687) :=
  EmptyBox.join 29 30580 case06llrlllrlrrrl case06llrlllrlrrrr

theorem case06llrlllrlrr : EmptyBox (config 8 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) 4 17814) :=
  EmptyBox.join 29 23687 case06llrlllrlrrl case06llrlllrlrrr

theorem case06llrlllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) 5 26988) :=
  EmptyBox.join 4 17814 case06llrlllrlrl case06llrlllrlrr

theorem case06llrlllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) 29 40098) :=
  EmptyBox.join 5 26988 case06llrlllrll case06llrlllrlr

theorem case06llrlllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) 5 19005) :=
  EmptyBox.join 29 40098 case06llrlllrl case06llrlllrr

theorem case06llrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 13553) :=
  EmptyBox.join 5 19005 case06llrllll case06llrlllr

theorem case06llrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) :=
  EmptyBox.join 20 13553 case06llrlll case06llrllr

theorem case06llrlrllrlrlllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) 29 21342) 4 29485) 29 33126) 4 25562) 5 20255) :=
  EmptyBox.join 29 26291 case06llrlrllrlrlllrl case06llrlrllrlrlllrr

theorem case06llrlrllrlrlll : EmptyBox (config 8 6) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) 29 21342) 4 29485) 29 33126) 4 25562) :=
  EmptyBox.join 5 20255 case06llrlrllrlrllll case06llrlrllrlrlllr

theorem case06llrlrllrlrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) 29 21342) 4 29485) 29 33126) :=
  EmptyBox.join 4 25562 case06llrlrllrlrlll case06llrlrllrlrllr

theorem case06llrlrllrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) 29 21342) 4 29485) :=
  EmptyBox.join 29 33126 case06llrlrllrlrll case06llrlrllrlrlr

theorem case06llrlrllrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) 29 21342) :=
  EmptyBox.join 4 29485 case06llrlrllrlrl case06llrlrllrlrr

theorem case06llrlrllrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) 3 21612) :=
  EmptyBox.join 29 21342 case06llrlrllrll case06llrlrllrlr

theorem case06llrlrllr : EmptyBox (config 8 6) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) 5 15133) :=
  EmptyBox.join 3 21612 case06llrlrllrl case06llrlrllrr

theorem case06llrlrll : EmptyBox (config 8 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) 29 49400) :=
  EmptyBox.join 5 15133 case06llrlrlll case06llrlrllr

theorem case06llrlrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) 20 11399) :=
  EmptyBox.join 29 49400 case06llrlrll case06llrlrlr

theorem case06llrlr : EmptyBox (config 8 6) (setLo (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) 4 22721) :=
  EmptyBox.join 20 11399 case06llrlrl case06llrlrr

theorem case06llrl : EmptyBox (config 8 6) (setHi (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) 3 27919) :=
  EmptyBox.join 4 22721 case06llrll case06llrlr

theorem case06llr : EmptyBox (config 8 6) (setLo (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) 4 14260) :=
  EmptyBox.join 3 27919 case06llrl case06llrr

theorem case06ll : EmptyBox (config 8 6) (setHi (setHi (seed (config 8 6)) 29 73224) 20 20419) :=
  EmptyBox.join 4 14260 case06lll case06llr

theorem case06l : EmptyBox (config 8 6) (setHi (seed (config 8 6)) 29 73224) :=
  EmptyBox.join 20 20419 case06ll case06lr

theorem case06 : EmptyBox (config 8 6) (seed (config 8 6)) :=
  EmptyBox.join 29 73224 case06l case06r

theorem done06 : rejects (config 8 6) := EmptyBox.done case06

theorem case07lllllllrrll : EmptyBox (config 8 7) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) 20 7822) 5 7982) 4 9599) 28 92361) 2 20748) :=
  EmptyBox.join 5 12670 case07lllllllrrlll case07lllllllrrllr

theorem case07lllllllrrl : EmptyBox (config 8 7) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) 20 7822) 5 7982) 4 9599) 28 92361) :=
  EmptyBox.join 2 20748 case07lllllllrrll case07lllllllrrlr

theorem case07lllllllrr : EmptyBox (config 8 7) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) 20 7822) 5 7982) 4 9599) :=
  EmptyBox.join 28 92361 case07lllllllrrl case07lllllllrrr

theorem case07lllllllr : EmptyBox (config 8 7) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) 20 7822) 5 7982) :=
  EmptyBox.join 4 9599 case07lllllllrl case07lllllllrr

theorem case07lllllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) 20 7822) :=
  EmptyBox.join 5 7982 case07llllllll case07lllllllr

theorem case07llllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) 2 23909) :=
  EmptyBox.join 20 7822 case07lllllll case07llllllr

theorem case07lllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) 4 19005) :=
  EmptyBox.join 2 23909 case07llllll case07lllllr

theorem case07llll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 10 22522) :=
  EmptyBox.join 4 19005 case07lllll case07llllr

theorem case07lll : EmptyBox (config 8 7) (setHi (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) :=
  EmptyBox.join 10 22522 case07llll case07lllr

theorem case07llrlllllrl : EmptyBox (config 8 7) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 3 25262) 2 21896) 28 85723) :=
  EmptyBox.join 5 24890 case07llrlllllrll case07llrlllllrlr

theorem case07llrlllllr : EmptyBox (config 8 7) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 3 25262) 2 21896) :=
  EmptyBox.join 28 85723 case07llrlllllrl case07llrlllllrr

theorem case07llrlllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 3 25262) :=
  EmptyBox.join 2 21896 case07llrllllll case07llrlllllr

theorem case07llrllll : EmptyBox (config 8 7) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) :=
  EmptyBox.join 3 25262 case07llrlllll case07llrllllr

theorem case07llrlllrlrlll : EmptyBox (config 8 7) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 4 11023) 29 49274) 3 22382) 28 84155) :=
  EmptyBox.join 2 21896 case07llrlllrlrllll case07llrlllrlrlllr

theorem case07llrlllrlrll : EmptyBox (config 8 7) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 4 11023) 29 49274) 3 22382) :=
  EmptyBox.join 28 84155 case07llrlllrlrlll case07llrlllrlrllr

theorem case07llrlllrlrl : EmptyBox (config 8 7) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 4 11023) 29 49274) :=
  EmptyBox.join 3 22382 case07llrlllrlrll case07llrlllrlrlr

theorem case07llrlllrlr : EmptyBox (config 8 7) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 4 11023) :=
  EmptyBox.join 29 49274 case07llrlllrlrl case07llrlllrlrr

theorem case07llrlllrl : EmptyBox (config 8 7) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) :=
  EmptyBox.join 4 11023 case07llrlllrll case07llrlllrlr

theorem case07llrlllrrlrll : EmptyBox (config 8 7) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 29 61257) 4 11023) 29 44034) 3 23255) :=
  EmptyBox.join 2 21896 case07llrlllrrlrlll case07llrlllrrlrllr

theorem case07llrlllrrlrl : EmptyBox (config 8 7) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 29 61257) 4 11023) 29 44034) :=
  EmptyBox.join 3 23255 case07llrlllrrlrll case07llrlllrrlrlr

theorem case07llrlllrrlr : EmptyBox (config 8 7) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 29 61257) 4 11023) :=
  EmptyBox.join 29 44034 case07llrlllrrlrl case07llrlllrrlrr

theorem case07llrlllrrl : EmptyBox (config 8 7) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) 29 61257) :=
  EmptyBox.join 4 11023 case07llrlllrrll case07llrlllrrlr

theorem case07llrlllrr : EmptyBox (config 8 7) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) 5 25635) :=
  EmptyBox.join 29 61257 case07llrlllrrl case07llrlllrrr

theorem case07llrlllr : EmptyBox (config 8 7) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) 29 31562) :=
  EmptyBox.join 5 25635 case07llrlllrl case07llrlllrr

theorem case07llrlll : EmptyBox (config 8 7) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) 20 12832) :=
  EmptyBox.join 29 31562 case07llrllll case07llrlllr

theorem case07llrll : EmptyBox (config 8 7) (setHi (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25887) :=
  EmptyBox.join 20 12832 case07llrlll case07llrllr

theorem case07llrl : EmptyBox (config 8 7) (setHi (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) :=
  EmptyBox.join 2 25887 case07llrll case07llrlr

theorem case07llrrlll : EmptyBox (config 8 7) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) 20 13845) :=
  EmptyBox.join 5 25201 case07llrrllll case07llrrlllr

theorem case07llrrll : EmptyBox (config 8 7) (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) 29 31562) :=
  EmptyBox.join 20 13845 case07llrrlll case07llrrllr

theorem case07llrrl : EmptyBox (config 8 7) (setHi (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) 2 25275) :=
  EmptyBox.join 29 31562 case07llrrll case07llrrlr

theorem case07llrr : EmptyBox (config 8 7) (setLo (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) 4 19005) :=
  EmptyBox.join 2 25275 case07llrrl case07llrrr

theorem case07llr : EmptyBox (config 8 7) (setLo (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) 5 19005) :=
  EmptyBox.join 4 19005 case07llrl case07llrr

theorem case07ll : EmptyBox (config 8 7) (setHi (setHi (seed (config 8 7)) 20 19832) 29 73733) :=
  EmptyBox.join 5 19005 case07lll case07llr

theorem case07l : EmptyBox (config 8 7) (setHi (seed (config 8 7)) 20 19832) :=
  EmptyBox.join 29 73733 case07ll case07lr

theorem case07 : EmptyBox (config 8 7) (seed (config 8 7)) :=
  EmptyBox.join 20 19832 case07l case07r

theorem done07 : rejects (config 8 7) := EmptyBox.done case07

theorem case11llllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 29 63507) :=
  EmptyBox.join 4 6393 case11lllllll case11llllllr

theorem case11lllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) :=
  EmptyBox.join 29 63507 case11llllll case11lllllr

theorem case11llllrlllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) 4 3252) :=
  EmptyBox.join 3 12961 case11llllrlllrrl case11llllrlllrrr

theorem case11llllrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) 5 6021) :=
  EmptyBox.join 4 3252 case11llllrlllrl case11llllrlllrr

theorem case11llllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) 20 5711) :=
  EmptyBox.join 5 6021 case11llllrllll case11llllrlllr

theorem case11llllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 29 69940) :=
  EmptyBox.join 20 5711 case11llllrlll case11llllrllr

theorem case11llllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) :=
  EmptyBox.join 29 69940 case11llllrll case11llllrlr

theorem case11llllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 20 4815) :=
  EmptyBox.join 5 6393 case11llllrrlll case11llllrrllr

theorem case11llllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) :=
  EmptyBox.join 20 4815 case11llllrrll case11llllrrlr

theorem case11llllrrrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 5 6393) :=
  EmptyBox.join 29 46435 case11llllrrrlllrl case11llllrrrlllrr

theorem case11llllrrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) :=
  EmptyBox.join 5 6393 case11llllrrrllll case11llllrrrlllr

theorem case11llllrrrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) 5 6393) :=
  EmptyBox.join 29 59417 case11llllrrrllrrrl case11llllrrrllrrrr

theorem case11llllrrrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) 29 44416) :=
  EmptyBox.join 5 6393 case11llllrrrllrrl case11llllrrrllrrr

theorem case11llllrrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) 2 27256) :=
  EmptyBox.join 29 44416 case11llllrrrllrl case11llllrrrllrr

theorem case11llllrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) 20 6095) :=
  EmptyBox.join 2 27256 case11llllrrrlll case11llllrrrllr

theorem case11llllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) 29 79318) :=
  EmptyBox.join 20 6095 case11llllrrrll case11llllrrrlr

theorem case11llllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) 4 6393) :=
  EmptyBox.join 29 79318 case11llllrrrl case11llllrrrr

theorem case11llllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) 2 23265) :=
  EmptyBox.join 4 6393 case11llllrrl case11llllrrr

theorem case11llllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 3 9503) :=
  EmptyBox.join 2 23265 case11llllrl case11llllrr

theorem case11llll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 3 9503 case11lllll case11llllr

theorem case11lllrllllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) 20 6270) :=
  EmptyBox.join 2 19274 case11lllrllllrlrll case11lllrllllrlrlr

theorem case11lllrllllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) 3 9396) :=
  EmptyBox.join 20 6270 case11lllrllllrlrl case11lllrllllrlrr

theorem case11lllrllllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) 2 23265) :=
  EmptyBox.join 3 9396 case11lllrllllrll case11lllrllllrlr

theorem case11lllrllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 5 6393) :=
  EmptyBox.join 2 23265 case11lllrllllrl case11lllrllllrr

theorem case11lllrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) :=
  EmptyBox.join 5 6393 case11lllrlllll case11lllrllllr

theorem case11lllrlllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) 5 6393) :=
  EmptyBox.join 29 32732 case11lllrlllrlrrl case11lllrlllrlrrr

theorem case11lllrlllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) 29 24787) :=
  EmptyBox.join 5 6393 case11lllrlllrlrl case11lllrlllrlrr

theorem case11lllrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) 2 26174) :=
  EmptyBox.join 29 24787 case11lllrlllrll case11lllrlllrlr

theorem case11lllrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 4 15653) :=
  EmptyBox.join 2 26174 case11lllrlllrl case11lllrlllrr

theorem case11lllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) :=
  EmptyBox.join 4 15653 case11lllrllll case11lllrlllr

theorem case11lllrllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) 5 6393) :=
  EmptyBox.join 4 15230 case11lllrllrrlrl case11lllrllrrlrr

theorem case11lllrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) 29 57661) :=
  EmptyBox.join 5 6393 case11lllrllrrll case11lllrllrrlr

theorem case11lllrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) 2 23265) :=
  EmptyBox.join 29 57661 case11lllrllrrl case11lllrllrrr

theorem case11lllrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) 29 43594) :=
  EmptyBox.join 2 23265 case11lllrllrl case11lllrllrr

theorem case11lllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) 20 9696) :=
  EmptyBox.join 29 43594 case11lllrlll case11lllrllr

theorem case11lllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) 29 74420) :=
  EmptyBox.join 20 9696 case11lllrll case11lllrlr

theorem case11lllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 29 74420 case11lllrl case11lllrr

theorem case11lll : EmptyBox (config 8 11) (setHi (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 4 11023 case11llll case11lllr

theorem case11llrlrlllrllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) 20 2943) :=
  EmptyBox.join 5 14375 case11llrlrlllrllrlrrl case11llrlrlllrllrlrrr

theorem case11llrlrlllrllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) 2 19992) :=
  EmptyBox.join 20 2943 case11llrlrlllrllrlrl case11llrlrlllrllrlrr

theorem case11llrlrlllrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) 28 64552) :=
  EmptyBox.join 2 19992 case11llrlrlllrllrll case11llrlrlllrllrlr

theorem case11llrlrlllrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) 29 27134) :=
  EmptyBox.join 28 64552 case11llrlrlllrllrl case11llrlrlllrllrr

theorem case11llrlrlllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 20 8677) :=
  EmptyBox.join 29 27134 case11llrlrlllrlll case11llrlrlllrllr

theorem case11llrlrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) :=
  EmptyBox.join 20 8677 case11llrlrlllrll case11llrlrlllrlr

theorem case11llrlrlllrrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) 2 20512) :=
  EmptyBox.join 2 22017 case11llrlrlllrrlllrl case11llrlrlllrrlllrr

theorem case11llrlrlllrrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) 5 14801) :=
  EmptyBox.join 2 20512 case11llrlrlllrrllll case11llrlrlllrrlllr

theorem case11llrlrlllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 7442) :=
  EmptyBox.join 5 14801 case11llrlrlllrrlll case11llrlrlllrrllr

theorem case11llrlrlllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) :=
  EmptyBox.join 20 7442 case11llrlrlllrrll case11llrlrlllrrlr

theorem case11llrlrlllrrrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) 2 21464) :=
  EmptyBox.join 20 3074 case11llrlrlllrrrllrrrl case11llrlrlllrrrllrrrr

theorem case11llrlrlllrrrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) 2 19763) :=
  EmptyBox.join 2 21464 case11llrlrlllrrrllrrl case11llrlrlllrrrllrrr

theorem case11llrlrlllrrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 29 28728) :=
  EmptyBox.join 2 19763 case11llrlrlllrrrllrl case11llrlrlllrrrllrr

theorem case11llrlrlllrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) :=
  EmptyBox.join 29 28728 case11llrlrlllrrrlll case11llrlrlllrrrllr

theorem case11llrlrlllrrrlrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) 29 37154) :=
  EmptyBox.join 2 22062 case11llrlrlllrrrlrrrrl case11llrlrlllrrrlrrrrr

theorem case11llrlrlllrrrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) 29 28728) :=
  EmptyBox.join 29 37154 case11llrlrlllrrrlrrrl case11llrlrlllrrrlrrrr

theorem case11llrlrlllrrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) 2 20512) :=
  EmptyBox.join 29 28728 case11llrlrlllrrrlrrl case11llrlrlllrrrlrrr

theorem case11llrlrlllrrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) 5 14992) :=
  EmptyBox.join 2 20512 case11llrlrlllrrrlrl case11llrlrlllrrrlrr

theorem case11llrlrlllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) 20 8676) :=
  EmptyBox.join 5 14992 case11llrlrlllrrrll case11llrlrlllrrrlr

theorem case11llrlrlllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) 4 14874) :=
  EmptyBox.join 20 8676 case11llrlrlllrrrl case11llrlrlllrrrr

theorem case11llrlrlllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 3 11524) :=
  EmptyBox.join 4 14874 case11llrlrlllrrl case11llrlrlllrrr

theorem case11llrlrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) :=
  EmptyBox.join 3 11524 case11llrlrlllrl case11llrlrlllrr

theorem case11llrlrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) :=
  EmptyBox.join 4 11023 case11llrlrllll case11llrlrlllr

theorem case11llrlrllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) 3 10490) :=
  EmptyBox.join 2 27394 case11llrlrllrlrrl case11llrlrllrlrrr

theorem case11llrlrllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 4 5089) :=
  EmptyBox.join 3 10490 case11llrlrllrlrl case11llrlrllrlrr

theorem case11llrlrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) :=
  EmptyBox.join 4 5089 case11llrlrllrll case11llrlrllrlr

theorem case11llrlrllrrlrlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) 20 6449) :=
  EmptyBox.join 5 13563 case11llrlrllrrlrllllll case11llrlrllrrlrlllllr

theorem case11llrlrllrrlrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) 2 25137) :=
  EmptyBox.join 20 6449 case11llrlrllrrlrlllll case11llrlrllrrlrllllr

theorem case11llrlrllrrlrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) :=
  EmptyBox.join 2 25137 case11llrlrllrrlrllll case11llrlrllrrlrlllr

theorem case11llrlrllrrlrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 5 15653) :=
  EmptyBox.join 28 55592 case11llrlrllrrlrllrl case11llrlrllrrlrllrr

theorem case11llrlrllrrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) :=
  EmptyBox.join 5 15653 case11llrlrllrrlrlll case11llrlrllrrlrllr

theorem case11llrlrllrrlrlrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) 5 15653) :=
  EmptyBox.join 1 21785 case11llrlrllrrlrlrrrrl case11llrlrllrrlrlrrrrr

theorem case11llrlrllrrlrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) 20 3492) :=
  EmptyBox.join 5 15653 case11llrlrllrrlrlrrrl case11llrlrllrrlrlrrrr

theorem case11llrlrllrrlrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) 29 19192) :=
  EmptyBox.join 20 3492 case11llrlrllrrlrlrrl case11llrlrllrrlrlrrr

theorem case11llrlrllrrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) 4 14640) :=
  EmptyBox.join 29 19192 case11llrlrllrrlrlrl case11llrlrllrrlrlrr

theorem case11llrlrllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) 20 8895) :=
  EmptyBox.join 4 14640 case11llrlrllrrlrll case11llrlrllrrlrlr

theorem case11llrlrllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) 3 11524) :=
  EmptyBox.join 20 8895 case11llrlrllrrlrl case11llrlrllrrlrr

theorem case11llrlrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) 2 27394) :=
  EmptyBox.join 3 11524 case11llrlrllrrll case11llrlrllrrlr

theorem case11llrlrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) 4 11023) :=
  EmptyBox.join 2 27394 case11llrlrllrrl case11llrlrllrrr

theorem case11llrlrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) 2 23502) :=
  EmptyBox.join 4 11023 case11llrlrllrl case11llrlrllrr

theorem case11llrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 28 91733) :=
  EmptyBox.join 2 23502 case11llrlrlll case11llrlrllr

theorem case11llrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) :=
  EmptyBox.join 28 91733 case11llrlrll case11llrlrlr

theorem case11llrlrrllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) 2 25887) :=
  EmptyBox.join 4 8510 case11llrlrrllrrlrl case11llrlrrllrrlrr

theorem case11llrlrrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) 29 81465) :=
  EmptyBox.join 2 25887 case11llrlrrllrrll case11llrlrrllrrlr

theorem case11llrlrrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) 3 10901) :=
  EmptyBox.join 29 81465 case11llrlrrllrrl case11llrlrrllrrr

theorem case11llrlrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 4 5039) :=
  EmptyBox.join 3 10901 case11llrlrrllrl case11llrlrrllrr

theorem case11llrlrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) :=
  EmptyBox.join 4 5039 case11llrlrrlll case11llrlrrllr

theorem case11llrlrrlrlrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) 2 23973) 4 15653) 3 11524) 1 22613) :=
  EmptyBox.join 2 27667 case11llrlrrlrlrlrll case11llrlrrlrlrlrlr

theorem case11llrlrrlrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) 2 23973) 4 15653) 3 11524) :=
  EmptyBox.join 1 22613 case11llrlrrlrlrlrl case11llrlrrlrlrlrr

theorem case11llrlrrlrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) 2 23973) 4 15653) :=
  EmptyBox.join 3 11524 case11llrlrrlrlrll case11llrlrrlrlrlr

theorem case11llrlrrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) 2 23973) :=
  EmptyBox.join 4 15653 case11llrlrrlrlrl case11llrlrrlrlrr

theorem case11llrlrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) 29 75663) :=
  EmptyBox.join 2 23973 case11llrlrrlrll case11llrlrrlrlr

theorem case11llrlrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) 4 11023) :=
  EmptyBox.join 29 75663 case11llrlrrlrl case11llrlrrlrr

theorem case11llrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) 20 8255) :=
  EmptyBox.join 4 11023 case11llrlrrll case11llrlrrlr

theorem case11llrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) 29 48790) :=
  EmptyBox.join 20 8255 case11llrlrrl case11llrlrrr

theorem case11llrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) 3 4812) :=
  EmptyBox.join 29 48790 case11llrlrl case11llrlrr

theorem case11llrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) 20 12462) :=
  EmptyBox.join 3 4812 case11llrll case11llrlr

theorem case11llr : EmptyBox (config 8 11) (setLo (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 20 12462 case11llrl case11llrr

theorem case11ll : EmptyBox (config 8 11) (setHi (setHi (seed (config 8 11)) 5 19005) 4 19005) :=
  EmptyBox.join 5 11023 case11lll case11llr

theorem case11lrlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 4 28754) 2 25510) :=
  EmptyBox.join 20 7406 case11lrllllll case11lrlllllr

theorem case11lrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 4 28754) :=
  EmptyBox.join 2 25510 case11lrlllll case11lrllllr

theorem case11lrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) :=
  EmptyBox.join 4 28754 case11lrllll case11lrlllr

theorem case11lrllrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 2 23603) 4 26160) :=
  EmptyBox.join 4 22444 case11lrllrlllll case11lrllrllllr

theorem case11lrllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 2 23603) :=
  EmptyBox.join 4 26160 case11lrllrllll case11lrllrlllr

theorem case11lrllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) :=
  EmptyBox.join 2 23603 case11lrllrlll case11lrllrllr

theorem case11lrllrlrllllllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 10939) 2 20857) 3 9503) 29 33865) 2 18668) :=
  EmptyBox.join 3 12393 case11lrllrlrllllllrrrl case11lrllrlrllllllrrrr

theorem case11lrllrlrllllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 10939) 2 20857) 3 9503) 29 33865) :=
  EmptyBox.join 2 18668 case11lrllrlrllllllrrl case11lrllrlrllllllrrr

theorem case11lrllrlrllllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 10939) 2 20857) 3 9503) :=
  EmptyBox.join 29 33865 case11lrllrlrllllllrl case11lrllrlrllllllrr

theorem case11lrllrlrllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 10939) 2 20857) :=
  EmptyBox.join 3 9503 case11lrllrlrlllllll case11lrllrlrllllllr

theorem case11lrllrlrlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 10939) :=
  EmptyBox.join 2 20857 case11lrllrlrllllll case11lrllrlrlllllr

theorem case11lrllrlrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) :=
  EmptyBox.join 20 10939 case11lrllrlrlllll case11lrllrlrllllr

theorem case11lrllrlrlllrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) 2 18648) :=
  EmptyBox.join 3 11891 case11lrllrlrlllrlrlrl case11lrllrlrlllrlrlrr

theorem case11lrllrlrlllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) :=
  EmptyBox.join 2 18648 case11lrllrlrlllrlrll case11lrllrlrlllrlrlr

theorem case11lrllrlrlllrlrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) 20 3953) 2 23452) 1 20637) :=
  EmptyBox.join 3 11568 case11lrllrlrlllrlrrrlll case11lrllrlrlllrlrrrllr

theorem case11lrllrlrlllrlrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) 20 3953) 2 23452) :=
  EmptyBox.join 1 20637 case11lrllrlrlllrlrrrll case11lrllrlrlllrlrrrlr

theorem case11lrllrlrlllrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) 20 3953) :=
  EmptyBox.join 2 23452 case11lrllrlrlllrlrrrl case11lrllrlrlllrlrrrr

theorem case11lrllrlrlllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) 2 20857) :=
  EmptyBox.join 20 3953 case11lrllrlrlllrlrrl case11lrllrlrlllrlrrr

theorem case11lrllrlrlllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) 3 7081) :=
  EmptyBox.join 2 20857 case11lrllrlrlllrlrl case11lrllrlrlllrlrr

theorem case11lrllrlrlllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11126) :=
  EmptyBox.join 3 7081 case11lrllrlrlllrll case11lrllrlrlllrlr

theorem case11lrllrlrlllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) :=
  EmptyBox.join 20 11126 case11lrllrlrlllrl case11lrllrlrlllrr

theorem case11lrllrlrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) :=
  EmptyBox.join 5 15653 case11lrllrlrllll case11lrllrlrlllr

theorem case11lrllrlrllrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11456) 2 23284) :=
  EmptyBox.join 29 35361 case11lrllrlrllrllll case11lrllrlrllrlllr

theorem case11lrllrlrllrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11456) :=
  EmptyBox.join 2 23284 case11lrllrlrllrlll case11lrllrlrllrllr

theorem case11lrllrlrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) :=
  EmptyBox.join 20 11456 case11lrllrlrllrll case11lrllrlrllrlr

theorem case11lrllrlrllrrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11853) 3 6241) 2 20857) 29 33865) :=
  EmptyBox.join 2 18676 case11lrllrlrllrrlrlrl case11lrllrlrllrrlrlrr

theorem case11lrllrlrllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11853) 3 6241) 2 20857) :=
  EmptyBox.join 29 33865 case11lrllrlrllrrlrll case11lrllrlrllrrlrlr

theorem case11lrllrlrllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11853) 3 6241) :=
  EmptyBox.join 2 20857 case11lrllrlrllrrlrl case11lrllrlrllrrlrr

theorem case11lrllrlrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) 20 11853) :=
  EmptyBox.join 3 6241 case11lrllrlrllrrll case11lrllrlrllrrlr

theorem case11lrllrlrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) 5 15653) :=
  EmptyBox.join 20 11853 case11lrllrlrllrrl case11lrllrlrllrrr

theorem case11lrllrlrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 4 23635) :=
  EmptyBox.join 5 15653 case11lrllrlrllrl case11lrllrlrllrr

theorem case11lrllrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) :=
  EmptyBox.join 4 23635 case11lrllrlrlll case11lrllrlrllr

theorem case11lrllrlrlrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 20 9422) 4 23635) 5 15653) :=
  EmptyBox.join 2 20857 case11lrllrlrlrllll case11lrllrlrlrlllr

theorem case11lrllrlrlrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 20 9422) 4 23635) :=
  EmptyBox.join 5 15653 case11lrllrlrlrlll case11lrllrlrlrllr

theorem case11lrllrlrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) 20 9422) :=
  EmptyBox.join 4 23635 case11lrllrlrlrll case11lrllrlrlrlr

theorem case11lrllrlrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 42748) :=
  EmptyBox.join 20 9422 case11lrllrlrlrl case11lrllrlrlrr

theorem case11lrllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) :=
  EmptyBox.join 29 42748 case11lrllrlrll case11lrllrlrlr

theorem case11lrllrlrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) 2 22251) :=
  EmptyBox.join 20 7406 case11lrllrlrrlll case11lrllrlrrllr

theorem case11lrllrlrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) 29 50423) :=
  EmptyBox.join 2 22251 case11lrllrlrrll case11lrllrlrrlr

theorem case11lrllrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) 4 26988) :=
  EmptyBox.join 29 50423 case11lrllrlrrl case11lrllrlrrr

theorem case11lrllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) 29 27432) :=
  EmptyBox.join 4 26988 case11lrllrlrl case11lrllrlrr

theorem case11lrllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) 2 27035) :=
  EmptyBox.join 29 27432 case11lrllrll case11lrllrlr

theorem case11lrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) 5 11023) :=
  EmptyBox.join 2 27035 case11lrllrl case11lrllrr

theorem case11lrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) 20 16926) :=
  EmptyBox.join 5 11023 case11lrlll case11lrllr

theorem case11lrl : EmptyBox (config 8 11) (setHi (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) 29 63899) :=
  EmptyBox.join 20 16926 case11lrll case11lrlr

theorem case11lr : EmptyBox (config 8 11) (setLo (setHi (seed (config 8 11)) 5 19005) 4 19005) :=
  EmptyBox.join 29 63899 case11lrl case11lrr

theorem case11l : EmptyBox (config 8 11) (setHi (seed (config 8 11)) 5 19005) :=
  EmptyBox.join 4 19005 case11ll case11lr

theorem case11rllllrrllrrllrrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) 28 51448) :=
  EmptyBox.join 2 22927 case11rllllrrllrrllrrrlll case11rllllrrllrrllrrrllr

theorem case11rllllrrllrrllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) 29 37183) :=
  EmptyBox.join 28 51448 case11rllllrrllrrllrrrll case11rllllrrllrrllrrrlr

theorem case11rllllrrllrrllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) 3 12022) :=
  EmptyBox.join 29 37183 case11rllllrrllrrllrrrl case11rllllrrllrrllrrrr

theorem case11rllllrrllrrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) 4 15522) :=
  EmptyBox.join 3 12022 case11rllllrrllrrllrrl case11rllllrrllrrllrrr

theorem case11rllllrrllrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) 2 21207) :=
  EmptyBox.join 4 15522 case11rllllrrllrrllrl case11rllllrrllrrllrr

theorem case11rllllrrllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) 28 71125) :=
  EmptyBox.join 2 21207 case11rllllrrllrrlll case11rllllrrllrrllr

theorem case11rllllrrllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) 5 24785) :=
  EmptyBox.join 28 71125 case11rllllrrllrrll case11rllllrrllrrlr

theorem case11rllllrrllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) 20 3216) :=
  EmptyBox.join 5 24785 case11rllllrrllrrl case11rllllrrllrrr

theorem case11rllllrrllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 4 10711) :=
  EmptyBox.join 20 3216 case11rllllrrllrl case11rllllrrllrr

theorem case11rllllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) :=
  EmptyBox.join 4 10711 case11rllllrrlll case11rllllrrllr

theorem case11rllllrrlrrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) 2 29754) :=
  EmptyBox.join 5 25433 case11rllllrrlrrrrll case11rllllrrlrrrrlr

theorem case11rllllrrlrrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) 29 23567) :=
  EmptyBox.join 2 29754 case11rllllrrlrrrrl case11rllllrrlrrrrr

theorem case11rllllrrlrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) 4 14073) :=
  EmptyBox.join 29 23567 case11rllllrrlrrrl case11rllllrrlrrrr

theorem case11rllllrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) 20 2864) :=
  EmptyBox.join 4 14073 case11rllllrrlrrl case11rllllrrlrrr

theorem case11rllllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 2 24700) :=
  EmptyBox.join 20 2864 case11rllllrrlrl case11rllllrrlrr

theorem case11rllllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) :=
  EmptyBox.join 2 24700 case11rllllrrll case11rllllrrlr

theorem case11rllllrrrlrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) 4 14073) :=
  EmptyBox.join 5 26988 case11rllllrrrlrrl case11rllllrrrlrrr

theorem case11rllllrrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) 2 24094) :=
  EmptyBox.join 4 14073 case11rllllrrrlrl case11rllllrrrlrr

theorem case11rllllrrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) 28 80480) :=
  EmptyBox.join 2 24094 case11rllllrrrll case11rllllrrrlr

theorem case11rllllrrr : EmptyBox (config 8 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) 20 6951) :=
  EmptyBox.join 28 80480 case11rllllrrrl case11rllllrrrr

theorem case11rllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) 3 9002) :=
  EmptyBox.join 20 6951 case11rllllrrl case11rllllrrr

theorem case11rllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) 4 7263) :=
  EmptyBox.join 3 9002 case11rllllrl case11rllllrr

theorem case11rllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) 20 15844) :=
  EmptyBox.join 4 7263 case11rlllll case11rllllr

theorem case11rlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 78497) :=
  EmptyBox.join 20 15844 case11rllll case11rlllr

theorem case11rll : EmptyBox (config 8 11) (setHi (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) :=
  EmptyBox.join 29 78497 case11rlll case11rllr

theorem case11rlrlrlllllllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) :=
  EmptyBox.join 4 22343 case11rlrlrlllllllrll case11rlrlrlllllllrlr

theorem case11rlrlrlllllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) 5 22315) :=
  EmptyBox.join 4 23580 case11rlrlrlllllllrrl case11rlrlrlllllllrrr

theorem case11rlrlrlllllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 3 11938) :=
  EmptyBox.join 5 22315 case11rlrlrlllllllrl case11rlrlrlllllllrr

theorem case11rlrlrlllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) :=
  EmptyBox.join 3 11938 case11rlrlrllllllll case11rlrlrlllllllr

theorem case11rlrlrllllllrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) 4 22343) :=
  EmptyBox.join 5 23075 case11rlrlrllllllrlrll case11rlrlrllllllrlrlr

theorem case11rlrlrllllllrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) 3 11938) :=
  EmptyBox.join 4 22343 case11rlrlrllllllrlrl case11rlrlrllllllrlrr

theorem case11rlrlrllllllrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) 2 23385) :=
  EmptyBox.join 3 11938 case11rlrlrllllllrll case11rlrlrllllllrlr

theorem case11rlrlrllllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) 2 20815) :=
  EmptyBox.join 2 23385 case11rlrlrllllllrl case11rlrlrllllllrr

theorem case11rlrlrllllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 28 59888) :=
  EmptyBox.join 2 20815 case11rlrlrlllllll case11rlrlrllllllr

theorem case11rlrlrlllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) :=
  EmptyBox.join 28 59888 case11rlrlrllllll case11rlrlrlllllr

theorem case11rlrlrllllrrll : EmptyBox (config 8 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) :=
  EmptyBox.join 5 29356 case11rlrlrllllrrlll case11rlrlrllllrrllr

theorem case11rlrlrllllrrlrl : EmptyBox (config 8 11) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) 2 23706) :=
  EmptyBox.join 4 23614 case11rlrlrllllrrlrll case11rlrlrllllrrlrlr

theorem case11rlrlrllllrrlr : EmptyBox (config 8 11) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) 2 21370) :=
  EmptyBox.join 2 23706 case11rlrlrllllrrlrl case11rlrlrllllrrlrr

theorem case11rlrlrllllrrl : EmptyBox (config 8 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) 28 57964) :=
  EmptyBox.join 2 21370 case11rlrlrllllrrll case11rlrlrllllrrlr

theorem case11rlrlrllllrr : EmptyBox (config 8 11) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) 3 11818) :=
  EmptyBox.join 28 57964 case11rlrlrllllrrl case11rlrlrllllrrr

theorem case11rlrlrllllr : EmptyBox (config 8 11) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) 5 26886) :=
  EmptyBox.join 3 11818 case11rlrlrllllrl case11rlrlrllllrr

theorem case11rlrlrllll : EmptyBox (config 8 11) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) 2 26933) :=
  EmptyBox.join 5 26886 case11rlrlrlllll case11rlrlrllllr

theorem case11rlrlrlll : EmptyBox (config 8 11) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 8 11)) 5 19005) 20 22787) 4 19005) 29 65567) 3 5799) 4 26952) 20 9868) 29 32270) :=
  EmptyBox.join 2 26933 case11rlrlrllll case11rlrlrlllr
