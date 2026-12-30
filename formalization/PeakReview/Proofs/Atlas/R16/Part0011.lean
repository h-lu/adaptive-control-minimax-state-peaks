module

public import PeakReview.Proofs.Atlas.R16.Tests0000
public import PeakReview.Proofs.Atlas.R16.Tests0001
public import PeakReview.Proofs.Atlas.R16.Tests0002
public import PeakReview.Proofs.Atlas.R16.Tests0003
public import PeakReview.Proofs.Atlas.R16.Tests0004
public import PeakReview.Proofs.Atlas.R16.Tests0005
public import PeakReview.Proofs.Atlas.R16.Tests0006
public import PeakReview.Proofs.Atlas.R16.Tests0007
public import PeakReview.Proofs.Atlas.R16.Tests0008
public import PeakReview.Proofs.Atlas.R16.Tests0009
public import PeakReview.Proofs.Atlas.R16.Tests0010
public import PeakReview.Proofs.Atlas.R16.Tests0011

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllrrr : EmptyBox (config 16 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) 5 25552) :=
  EmptyBox.join 4 11655 case00lllrrrl case00lllrrrr

theorem case00lllrr : EmptyBox (config 16 0) (setLo (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 4 7646) :=
  EmptyBox.join 5 25552 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 16 0) (setLo (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) :=
  EmptyBox.join 4 7646 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 16 0) (setHi (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) :=
  EmptyBox.join 5 19005 case00llll case00lllr

theorem case00llrrlr : EmptyBox (config 16 0) (setLo (setHi (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) 4 7755) :=
  EmptyBox.join 5 25342 case00llrrlrl case00llrrlrr

theorem case00llrrl : EmptyBox (config 16 0) (setHi (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) 29 32722) :=
  EmptyBox.join 4 7755 case00llrrll case00llrrlr

theorem case00llrr : EmptyBox (config 16 0) (setLo (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) 5 19005) :=
  EmptyBox.join 29 32722 case00llrrl case00llrrr

theorem case00llr : EmptyBox (config 16 0) (setLo (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) 29 21086) :=
  EmptyBox.join 5 19005 case00llrl case00llrr

theorem case00ll : EmptyBox (config 16 0) (setHi (setHi (seed (config 16 0)) 4 17192) 29 48790) :=
  EmptyBox.join 29 21086 case00lll case00llr

theorem case00l : EmptyBox (config 16 0) (setHi (seed (config 16 0)) 4 17192) :=
  EmptyBox.join 29 48790 case00ll case00lr

theorem case00rrll : EmptyBox (config 16 0) (setHi (setHi (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) 4 23848) :=
  EmptyBox.join 5 26988 case00rrlll case00rrllr

theorem case00rrl : EmptyBox (config 16 0) (setHi (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) 29 48790) :=
  EmptyBox.join 4 23848 case00rrll case00rrlr

theorem case00rr : EmptyBox (config 16 0) (setLo (setLo (seed (config 16 0)) 4 17192) 5 19005) :=
  EmptyBox.join 29 48790 case00rrl case00rrr

theorem case00r : EmptyBox (config 16 0) (setLo (seed (config 16 0)) 4 17192) :=
  EmptyBox.join 5 19005 case00rl case00rr

theorem case00 : EmptyBox (config 16 0) (seed (config 16 0)) :=
  EmptyBox.join 4 17192 case00l case00r

theorem done00 : rejects (config 16 0) := EmptyBox.done case00

theorem case01lllllrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) 5 8241) :=
  EmptyBox.join 5 12570 case01lllllrllrl case01lllllrllrr

theorem case01lllllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) 28 59565) :=
  EmptyBox.join 5 8241 case01lllllrlll case01lllllrllr

theorem case01lllllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 4 7982) :=
  EmptyBox.join 28 59565 case01lllllrll case01lllllrlr

theorem case01lllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) :=
  EmptyBox.join 4 7982 case01lllllrl case01lllllrr

theorem case01lllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) :=
  EmptyBox.join 2 25887 case01llllll case01lllllr

theorem case01llllrllllrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) 3 20376) :=
  EmptyBox.join 4 14375 case01llllrllllrrll case01llllrllllrrlr

theorem case01llllrllllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) 2 21896) :=
  EmptyBox.join 3 20376 case01llllrllllrrl case01llllrllllrrr

theorem case01llllrllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) 4 11023) :=
  EmptyBox.join 2 21896 case01llllrllllrl case01llllrllllrr

theorem case01llllrllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 20 10261) :=
  EmptyBox.join 4 11023 case01llllrlllll case01llllrllllr

theorem case01llllrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) :=
  EmptyBox.join 20 10261 case01llllrllll case01llllrlllr

theorem case01llllrllrrlllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) 2 21896) :=
  EmptyBox.join 5 27627 case01llllrllrrlllrl case01llllrllrrlllrr

theorem case01llllrllrrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 28 65600) :=
  EmptyBox.join 2 21896 case01llllrllrrllll case01llllrllrrlllr

theorem case01llllrllrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) :=
  EmptyBox.join 28 65600 case01llllrllrrlll case01llllrllrrllr

theorem case01llllrllrrlrrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) 19 12623) :=
  EmptyBox.join 2 23140 case01llllrllrrlrrrlll case01llllrllrrlrrrllr

theorem case01llllrllrrlrrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) 29 37154) :=
  EmptyBox.join 19 12623 case01llllrllrrlrrrll case01llllrllrrlrrrlr

theorem case01llllrllrrlrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) 2 19346) :=
  EmptyBox.join 29 37154 case01llllrllrrlrrrl case01llllrllrrlrrrr

theorem case01llllrllrrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) 5 27627) :=
  EmptyBox.join 2 19346 case01llllrllrrlrrl case01llllrllrrlrrr

theorem case01llllrllrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) 29 28728) :=
  EmptyBox.join 5 27627 case01llllrllrrlrl case01llllrllrrlrr

theorem case01llllrllrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) 20 13710) :=
  EmptyBox.join 29 28728 case01llllrllrrll case01llllrllrrlr

theorem case01llllrllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) 4 11023) :=
  EmptyBox.join 20 13710 case01llllrllrrl case01llllrllrrr

theorem case01llllrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) 5 23905) :=
  EmptyBox.join 4 11023 case01llllrllrl case01llllrllrr

theorem case01llllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 3 25889) :=
  EmptyBox.join 5 23905 case01llllrlll case01llllrllr

theorem case01llllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) :=
  EmptyBox.join 3 25889 case01llllrll case01llllrlr

theorem case01llllrrllllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) 5 21617) :=
  EmptyBox.join 2 29639 case01llllrrllllrll case01llllrrllllrlr

theorem case01llllrrllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) 4 2771) :=
  EmptyBox.join 5 21617 case01llllrrllllrl case01llllrrllllrr

theorem case01llllrrllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 23265) :=
  EmptyBox.join 4 2771 case01llllrrlllll case01llllrrllllr

theorem case01llllrrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) :=
  EmptyBox.join 3 23265 case01llllrrllll case01llllrrlllr

theorem case01llllrrllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) 20 12202) :=
  EmptyBox.join 29 28728 case01llllrrllrlll case01llllrrllrllr

theorem case01llllrrllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) 3 26875) :=
  EmptyBox.join 20 12202 case01llllrrllrll case01llllrrllrlr

theorem case01llllrrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) 4 9496) :=
  EmptyBox.join 3 26875 case01llllrrllrl case01llllrrllrr

theorem case01llllrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 28 60292) :=
  EmptyBox.join 4 9496 case01llllrrlll case01llllrrllr

theorem case01llllrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) :=
  EmptyBox.join 28 60292 case01llllrrll case01llllrrlr

theorem case01llllrrrlllrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) 4 6393) :=
  EmptyBox.join 29 28728 case01llllrrrlllrlrrl case01llllrrrlllrlrrr

theorem case01llllrrrlllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) 3 18861) :=
  EmptyBox.join 4 6393 case01llllrrrlllrlrl case01llllrrrlllrlrr

theorem case01llllrrrlllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) 20 11103) :=
  EmptyBox.join 3 18861 case01llllrrrlllrll case01llllrrrlllrlr

theorem case01llllrrrlllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) 2 29630) :=
  EmptyBox.join 20 11103 case01llllrrrlllrl case01llllrrrlllrr

theorem case01llllrrrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 28 54126) :=
  EmptyBox.join 2 29630 case01llllrrrllll case01llllrrrlllr

theorem case01llllrrrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) :=
  EmptyBox.join 28 54126 case01llllrrrlll case01llllrrrllr

theorem case01llllrrrlrlrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) 19 16509) :=
  EmptyBox.join 4 14375 case01llllrrrlrlrlll case01llllrrrlrlrllr

theorem case01llllrrrlrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) 2 28837) :=
  EmptyBox.join 19 16509 case01llllrrrlrlrll case01llllrrrlrlrlr

theorem case01llllrrrlrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) 20 5844) :=
  EmptyBox.join 2 28837 case01llllrrrlrlrl case01llllrrrlrlrr

theorem case01llllrrrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) 20 13207) :=
  EmptyBox.join 20 5844 case01llllrrrlrll case01llllrrrlrlr

theorem case01llllrrrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) 4 11023) :=
  EmptyBox.join 20 13207 case01llllrrrlrl case01llllrrrlrr

theorem case01llllrrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) :=
  EmptyBox.join 4 11023 case01llllrrrll case01llllrrrlr

theorem case01llllrrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) 3 23265) :=
  EmptyBox.join 4 7982 case01llllrrrrl case01llllrrrrr

theorem case01llllrrr : EmptyBox (config 16 1) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) 5 25832) :=
  EmptyBox.join 3 23265 case01llllrrrl case01llllrrrr

theorem case01llllrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) 2 25887) :=
  EmptyBox.join 5 25832 case01llllrrl case01llllrrr

theorem case01llllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) 5 17364) :=
  EmptyBox.join 2 25887 case01llllrl case01llllrr

theorem case01llll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 28 91644) :=
  EmptyBox.join 5 17364 case01lllll case01llllr

theorem case01lll : EmptyBox (config 16 1) (setHi (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) :=
  EmptyBox.join 28 91644 case01llll case01lllr

theorem case01llrrl : EmptyBox (config 16 1) (setHi (setLo (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) 20 14876) :=
  EmptyBox.join 4 7982 case01llrrll case01llrrlr

theorem case01llrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) 5 17927) :=
  EmptyBox.join 20 14876 case01llrrl case01llrrr

theorem case01llr : EmptyBox (config 16 1) (setLo (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 48790) :=
  EmptyBox.join 5 17927 case01llrl case01llrr

theorem case01ll : EmptyBox (config 16 1) (setHi (setHi (seed (config 16 1)) 20 22212) 4 19005) :=
  EmptyBox.join 29 48790 case01lll case01llr

theorem case01lrlrllllllrllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 27354) :=
  EmptyBox.join 2 20375 case01lrlrllllllrllrl case01lrlrllllllrllrr

theorem case01lrlrllllllrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) :=
  EmptyBox.join 5 27354 case01lrlrllllllrlll case01lrlrllllllrllr

theorem case01lrlrllllllrlrr : EmptyBox (config 16 1) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) 5 28409) :=
  EmptyBox.join 4 28138 case01lrlrllllllrlrrl case01lrlrllllllrlrrr

theorem case01lrlrllllllrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) 4 24785) :=
  EmptyBox.join 5 28409 case01lrlrllllllrlrl case01lrlrllllllrlrr

theorem case01lrlrllllllrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) 3 21561) :=
  EmptyBox.join 4 24785 case01lrlrllllllrll case01lrlrllllllrlr

theorem case01lrlrllllllr : EmptyBox (config 16 1) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) 5 23434) :=
  EmptyBox.join 3 21561 case01lrlrllllllrl case01lrlrllllllrr

theorem case01lrlrllllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) 20 14484) :=
  EmptyBox.join 5 23434 case01lrlrlllllll case01lrlrllllllr

theorem case01lrlrlllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) 2 23265) :=
  EmptyBox.join 20 14484 case01lrlrllllll case01lrlrlllllr

theorem case01lrlrllll : EmptyBox (config 16 1) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) 19 15954) :=
  EmptyBox.join 2 23265 case01lrlrlllll case01lrlrllllr

theorem case01lrlrlll : EmptyBox (config 16 1) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) 28 70821) :=
  EmptyBox.join 19 15954 case01lrlrllll case01lrlrlllr

theorem case01lrlrll : EmptyBox (config 16 1) (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) :=
  EmptyBox.join 28 70821 case01lrlrlll case01lrlrllr

theorem case01lrlrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) 29 31407) :=
  EmptyBox.join 2 23265 case01lrlrlrl case01lrlrlrr

theorem case01lrlrl : EmptyBox (config 16 1) (setHi (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) 3 26091) :=
  EmptyBox.join 29 31407 case01lrlrll case01lrlrlr

theorem case01lrlr : EmptyBox (config 16 1) (setLo (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) 5 10543) :=
  EmptyBox.join 3 26091 case01lrlrl case01lrlrr

theorem case01lrl : EmptyBox (config 16 1) (setHi (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) 29 66365) :=
  EmptyBox.join 5 10543 case01lrll case01lrlr

theorem case01lr : EmptyBox (config 16 1) (setLo (setHi (seed (config 16 1)) 20 22212) 4 19005) :=
  EmptyBox.join 29 66365 case01lrl case01lrr

theorem case01l : EmptyBox (config 16 1) (setHi (seed (config 16 1)) 20 22212) :=
  EmptyBox.join 4 19005 case01ll case01lr

theorem case01 : EmptyBox (config 16 1) (seed (config 16 1)) :=
  EmptyBox.join 20 22212 case01l case01r

theorem done01 : rejects (config 16 1) := EmptyBox.done case01

theorem case03llllllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) 2 20787) :=
  EmptyBox.join 4 7982 case03llllllllrl case03llllllllrr

theorem case03llllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) 29 72942) :=
  EmptyBox.join 2 20787 case03lllllllll case03llllllllr

theorem case03lllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 7682) :=
  EmptyBox.join 29 72942 case03llllllll case03lllllllr

theorem case03llllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) :=
  EmptyBox.join 20 7682 case03lllllll case03llllllr

theorem case03lllllrllrllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) 28 65200) :=
  EmptyBox.join 2 28494 case03lllllrllrlllll case03lllllrllrllllr

theorem case03lllllrllrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) 29 49849) :=
  EmptyBox.join 28 65200 case03lllllrllrllll case03lllllrllrlllr

theorem case03lllllrllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) 3 23265) :=
  EmptyBox.join 29 49849 case03lllllrllrlll case03lllllrllrllr

theorem case03lllllrllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) 20 7001) :=
  EmptyBox.join 3 23265 case03lllllrllrll case03lllllrllrlr

theorem case03lllllrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 5 10047) :=
  EmptyBox.join 20 7001 case03lllllrllrl case03lllllrllrr

theorem case03lllllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) :=
  EmptyBox.join 5 10047 case03lllllrlll case03lllllrllr

theorem case03lllllrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) 29 78704) :=
  EmptyBox.join 20 4541 case03lllllrlrll case03lllllrlrlr

theorem case03lllllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) 4 9305) :=
  EmptyBox.join 29 78704 case03lllllrlrl case03lllllrlrr

theorem case03lllllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) 20 10106) :=
  EmptyBox.join 4 9305 case03lllllrll case03lllllrlr

theorem case03lllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) 2 23975) :=
  EmptyBox.join 20 10106 case03lllllrl case03lllllrr

theorem case03lllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) 28 94847) :=
  EmptyBox.join 2 23975 case03llllll case03lllllr

theorem case03llll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) 4 19005) :=
  EmptyBox.join 28 94847 case03lllll case03llllr

theorem case03lll : EmptyBox (config 16 3) (setHi (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) 20 14482) :=
  EmptyBox.join 4 19005 case03llll case03lllr

theorem case03ll : EmptyBox (config 16 3) (setHi (setHi (seed (config 16 3)) 20 21152) 5 19005) :=
  EmptyBox.join 20 14482 case03lll case03llr

theorem case03lrllllllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 9767) :=
  EmptyBox.join 2 21896 case03lrllllllrll case03lrllllllrlr

theorem case03lrllllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) :=
  EmptyBox.join 20 9767 case03lrllllllrl case03lrllllllrr

theorem case03lrllllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) :=
  EmptyBox.join 4 11023 case03lrlllllll case03lrllllllr

theorem case03lrlllllrrllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) 28 61714) :=
  EmptyBox.join 5 28310 case03lrlllllrrllrll case03lrlllllrrllrlr

theorem case03lrlllllrrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 21896) :=
  EmptyBox.join 28 61714 case03lrlllllrrllrl case03lrlllllrrllrr

theorem case03lrlllllrrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) :=
  EmptyBox.join 2 21896 case03lrlllllrrlll case03lrlllllrrllr

theorem case03lrlllllrrlrrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) 5 28512) :=
  EmptyBox.join 29 37154 case03lrlllllrrlrrlrl case03lrlllllrrlrrlrr

theorem case03lrlllllrrlrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) 28 58660) :=
  EmptyBox.join 5 28512 case03lrlllllrrlrrll case03lrlllllrrlrrlr

theorem case03lrlllllrrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) 2 19156) :=
  EmptyBox.join 28 58660 case03lrlllllrrlrrl case03lrlllllrrlrrr

theorem case03lrlllllrrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) 29 28728) :=
  EmptyBox.join 2 19156 case03lrlllllrrlrl case03lrlllllrrlrr

theorem case03lrlllllrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) 20 12153) :=
  EmptyBox.join 29 28728 case03lrlllllrrll case03lrlllllrrlr

theorem case03lrlllllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) 4 11023) :=
  EmptyBox.join 20 12153 case03lrlllllrrl case03lrlllllrrr

theorem case03lrlllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) 5 24911) :=
  EmptyBox.join 4 11023 case03lrlllllrl case03lrlllllrr

theorem case03lrlllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 3 25889) :=
  EmptyBox.join 5 24911 case03lrllllll case03lrlllllr

theorem case03lrllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) :=
  EmptyBox.join 3 25889 case03lrlllll case03lrllllr

theorem case03lrlllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) :=
  EmptyBox.join 3 23265 case03lrlllrlll case03lrlllrllr

theorem case03lrlllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 5 26232) :=
  EmptyBox.join 3 23265 case03lrlllrlrl case03lrlllrlrr

theorem case03lrlllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) :=
  EmptyBox.join 5 26232 case03lrlllrll case03lrlllrlr

theorem case03lrlllrrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) :=
  EmptyBox.join 20 6400 case03lrlllrrllll case03lrlllrrlllr

theorem case03lrlllrrllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) 29 28728) :=
  EmptyBox.join 2 28777 case03lrlllrrllrrl case03lrlllrrllrrr

theorem case03lrlllrrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) 5 26988) :=
  EmptyBox.join 29 28728 case03lrlllrrllrl case03lrlllrrllrr

theorem case03lrlllrrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) 3 23265) :=
  EmptyBox.join 5 26988 case03lrlllrrlll case03lrlllrrllr

theorem case03lrlllrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) 20 14531) :=
  EmptyBox.join 3 23265 case03lrlllrrll case03lrlllrrlr

theorem case03lrlllrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) 4 10987) :=
  EmptyBox.join 20 14531 case03lrlllrrl case03lrlllrrr

theorem case03lrlllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) 2 25887) :=
  EmptyBox.join 4 10987 case03lrlllrl case03lrlllrr

theorem case03lrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 28 85068) :=
  EmptyBox.join 2 25887 case03lrllll case03lrlllr

theorem case03lrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) :=
  EmptyBox.join 28 85068 case03lrlll case03lrllr

theorem case03lrlrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) 20 14724) :=
  EmptyBox.join 4 10394 case03lrlrlll case03lrlrllr

theorem case03lrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) 3 26481) :=
  EmptyBox.join 20 14724 case03lrlrll case03lrlrlr

theorem case03lrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 48790) :=
  EmptyBox.join 3 26481 case03lrlrl case03lrlrr

theorem case03lrl : EmptyBox (config 16 3) (setHi (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) :=
  EmptyBox.join 29 48790 case03lrll case03lrlr

theorem case03lrrlllllrllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) 2 20375) :=
  EmptyBox.join 2 22051 case03lrrlllllrllrlrl case03lrrlllllrllrlrr

theorem case03lrrlllllrllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) 20 11221) :=
  EmptyBox.join 2 20375 case03lrrlllllrllrll case03lrrlllllrllrlr

theorem case03lrrlllllrllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 5 28138) :=
  EmptyBox.join 20 11221 case03lrrlllllrllrl case03lrrlllllrllrr

theorem case03lrrlllllrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) :=
  EmptyBox.join 5 28138 case03lrrlllllrlll case03lrrlllllrllr

theorem case03lrrlllllrlrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) 20 11764) :=
  EmptyBox.join 5 28138 case03lrrlllllrlrlll case03lrrlllllrlrllr

theorem case03lrrlllllrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) 2 20375) :=
  EmptyBox.join 20 11764 case03lrrlllllrlrll case03lrrlllllrlrlr

theorem case03lrrlllllrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) 4 24785) :=
  EmptyBox.join 2 20375 case03lrrlllllrlrl case03lrrlllllrlrr

theorem case03lrrlllllrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) 3 21273) :=
  EmptyBox.join 4 24785 case03lrrlllllrll case03lrrlllllrlr

theorem case03lrrlllllr : EmptyBox (config 16 3) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) 5 24785) :=
  EmptyBox.join 3 21273 case03lrrlllllrl case03lrrlllllrr

theorem case03lrrlllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) 19 12283) :=
  EmptyBox.join 5 24785 case03lrrllllll case03lrrlllllr

theorem case03lrrllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) 2 23265) :=
  EmptyBox.join 19 12283 case03lrrlllll case03lrrllllr

theorem case03lrrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 28 71179) :=
  EmptyBox.join 2 23265 case03lrrllll case03lrrlllr

theorem case03lrrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) :=
  EmptyBox.join 28 71179 case03lrrlll case03lrrllr

theorem case03lrrlrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 20 14185) :=
  EmptyBox.join 4 24785 case03lrrlrlll case03lrrlrllr

theorem case03lrrlrl : EmptyBox (config 16 3) (setHi (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) :=
  EmptyBox.join 20 14185 case03lrrlrll case03lrrlrlr

theorem case03lrrlrrllll : EmptyBox (config 16 3) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) 2 29418) :=
  EmptyBox.join 5 26559 case03lrrlrrlllll case03lrrlrrllllr

theorem case03lrrlrrlll : EmptyBox (config 16 3) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) 29 43304) :=
  EmptyBox.join 2 29418 case03lrrlrrllll case03lrrlrrlllr

theorem case03lrrlrrll : EmptyBox (config 16 3) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) 28 47727) :=
  EmptyBox.join 29 43304 case03lrrlrrlll case03lrrlrrllr

theorem case03lrrlrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) 4 28471) :=
  EmptyBox.join 28 47727 case03lrrlrrll case03lrrlrrlr

theorem case03lrrlrr : EmptyBox (config 16 3) (setLo (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) 2 23265) :=
  EmptyBox.join 4 28471 case03lrrlrrl case03lrrlrrr

theorem case03lrrlr : EmptyBox (config 16 3) (setLo (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) 29 27783) :=
  EmptyBox.join 2 23265 case03lrrlrl case03lrrlrr

theorem case03lrrl : EmptyBox (config 16 3) (setHi (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) 29 64737) :=
  EmptyBox.join 29 27783 case03lrrll case03lrrlr

theorem case03lrr : EmptyBox (config 16 3) (setLo (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) 4 19005) :=
  EmptyBox.join 29 64737 case03lrrl case03lrrr

theorem case03lr : EmptyBox (config 16 3) (setLo (setHi (seed (config 16 3)) 20 21152) 5 19005) :=
  EmptyBox.join 4 19005 case03lrl case03lrr

theorem case03l : EmptyBox (config 16 3) (setHi (seed (config 16 3)) 20 21152) :=
  EmptyBox.join 5 19005 case03ll case03lr

theorem case03 : EmptyBox (config 16 3) (seed (config 16 3)) :=
  EmptyBox.join 20 21152 case03l case03r

theorem done03 : rejects (config 16 3) := EmptyBox.done case03

theorem case04lllllllrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) 2 24188) :=
  EmptyBox.join 5 15199 case04lllllllrrll case04lllllllrrlr

theorem case04lllllllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) 4 5266) :=
  EmptyBox.join 2 24188 case04lllllllrrl case04lllllllrrr

theorem case04lllllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) 5 11023) :=
  EmptyBox.join 4 5266 case04lllllllrl case04lllllllrr

theorem case04lllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) 4 9850) :=
  EmptyBox.join 5 11023 case04llllllll case04lllllllr

theorem case04llllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 20 12436) :=
  EmptyBox.join 4 9850 case04lllllll case04llllllr

theorem case04lllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) :=
  EmptyBox.join 20 12436 case04llllll case04lllllr

theorem case04llllrllllrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) 4 3786) :=
  EmptyBox.join 4 7835 case04llllrllllrlllrl case04llllrllllrlllrr

theorem case04llllrllllrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 2 20375) :=
  EmptyBox.join 4 3786 case04llllrllllrllll case04llllrllllrlllr

theorem case04llllrllllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) :=
  EmptyBox.join 2 20375 case04llllrllllrlll case04llllrllllrllr

theorem case04llllrllllrlrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) 4 7612) :=
  EmptyBox.join 2 20078 case04llllrllllrlrrrl case04llllrllllrlrrrr

theorem case04llllrllllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) 4 3254) :=
  EmptyBox.join 4 7612 case04llllrllllrlrrl case04llllrllllrlrrr

theorem case04llllrllllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) 5 26988) :=
  EmptyBox.join 4 3254 case04llllrllllrlrl case04llllrllllrlrr

theorem case04llllrllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) 28 89211) :=
  EmptyBox.join 5 26988 case04llllrllllrll case04llllrllllrlr

theorem case04llllrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) 3 21717) :=
  EmptyBox.join 28 89211 case04llllrllllrl case04llllrllllrr

theorem case04llllrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) 2 23265) :=
  EmptyBox.join 3 21717 case04llllrlllll case04llllrllllr

theorem case04llllrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 19 9970) :=
  EmptyBox.join 2 23265 case04llllrllll case04llllrlllr

theorem case04llllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) :=
  EmptyBox.join 19 9970 case04llllrlll case04llllrllr

theorem case04llllrlrrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) 3 21333) :=
  EmptyBox.join 5 23635 case04llllrlrrllllrl case04llllrlrrllllrr

theorem case04llllrlrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) 5 26988) :=
  EmptyBox.join 3 21333 case04llllrlrrlllll case04llllrlrrllllr

theorem case04llllrlrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) 29 24958) :=
  EmptyBox.join 5 26988 case04llllrlrrllll case04llllrlrrlllr

theorem case04llllrlrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) 2 27446) :=
  EmptyBox.join 29 24958 case04llllrlrrlll case04llllrlrrllr

theorem case04llllrlrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) 28 85348) :=
  EmptyBox.join 2 27446 case04llllrlrrll case04llllrlrrlr

theorem case04llllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) 4 6077) :=
  EmptyBox.join 28 85348 case04llllrlrrl case04llllrlrrr

theorem case04llllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19376) :=
  EmptyBox.join 4 6077 case04llllrlrl case04llllrlrr

theorem case04llllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) :=
  EmptyBox.join 29 19376 case04llllrll case04llllrlr

theorem case04llllrrllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) 4 14041) :=
  EmptyBox.join 5 22859 case04llllrrlllllll case04llllrrllllllr

theorem case04llllrrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 2 21610) :=
  EmptyBox.join 4 14041 case04llllrrllllll case04llllrrlllllr

theorem case04llllrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) :=
  EmptyBox.join 2 21610 case04llllrrlllll case04llllrrllllr

theorem case04llllrrlllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) :=
  EmptyBox.join 4 12142 case04llllrrlllrlrll case04llllrrlllrlrlr

theorem case04llllrrlllrlrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) 19 8981) :=
  EmptyBox.join 4 12243 case04llllrrlllrlrrll case04llllrrlllrlrrlr

theorem case04llllrrlllrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) 5 30106) :=
  EmptyBox.join 19 8981 case04llllrrlllrlrrl case04llllrrlllrlrrr

theorem case04llllrrlllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 3 22321) :=
  EmptyBox.join 5 30106 case04llllrrlllrlrl case04llllrrlllrlrr

theorem case04llllrrlllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) :=
  EmptyBox.join 3 22321 case04llllrrlllrll case04llllrrlllrlr

theorem case04llllrrlllrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 7956) :=
  EmptyBox.join 4 15944 case04llllrrlllrrlll case04llllrrlllrrllr

theorem case04llllrrlllrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) :=
  EmptyBox.join 19 7956 case04llllrrlllrrll case04llllrrlllrrlr

theorem case04llllrrlllrrrllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) 3 22312) 2 21653) :=
  EmptyBox.join 5 31392 case04llllrrlllrrrllrll case04llllrrlllrrrllrlr

theorem case04llllrrlllrrrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) 3 22312) :=
  EmptyBox.join 2 21653 case04llllrrlllrrrllrl case04llllrrlllrrrllrr

theorem case04llllrrlllrrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) :=
  EmptyBox.join 3 22312 case04llllrrlllrrrlll case04llllrrlllrrrllr

theorem case04llllrrlllrrrlrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) 2 20891) 4 17042) 3 21144) :=
  EmptyBox.join 5 31392 case04llllrrlllrrrlrlrrl case04llllrrlllrrrlrlrrr

theorem case04llllrrlllrrrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) 2 20891) 4 17042) :=
  EmptyBox.join 3 21144 case04llllrrlllrrrlrlrl case04llllrrlllrrrlrlrr

theorem case04llllrrlllrrrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) 2 20891) :=
  EmptyBox.join 4 17042 case04llllrrlllrrrlrll case04llllrrlllrrrlrlr

theorem case04llllrrlllrrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) 4 15940) :=
  EmptyBox.join 2 20891 case04llllrrlllrrrlrl case04llllrrlllrrrlrr

theorem case04llllrrlllrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) 19 9024) :=
  EmptyBox.join 4 15940 case04llllrrlllrrrll case04llllrrlllrrrlr

theorem case04llllrrlllrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) 5 29491) :=
  EmptyBox.join 19 9024 case04llllrrlllrrrl case04llllrrlllrrrr

theorem case04llllrrlllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) 4 14041) :=
  EmptyBox.join 5 29491 case04llllrrlllrrl case04llllrrlllrrr

theorem case04llllrrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) 5 26431) :=
  EmptyBox.join 4 14041 case04llllrrlllrl case04llllrrlllrr

theorem case04llllrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) 28 84243) :=
  EmptyBox.join 5 26431 case04llllrrllll case04llllrrlllr

theorem case04llllrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 2 23874) :=
  EmptyBox.join 28 84243 case04llllrrlll case04llllrrllr

theorem case04llllrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) :=
  EmptyBox.join 2 23874 case04llllrrll case04llllrrlr

theorem case04llllrrrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 2 23966) 5 26349) :=
  EmptyBox.join 5 23265 case04llllrrrllllll case04llllrrrlllllr

theorem case04llllrrrllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 2 23966) 5 26349) 19 11560) :=
  EmptyBox.join 4 12972 case04llllrrrllllrll case04llllrrrllllrlr

theorem case04llllrrrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 2 23966) 5 26349) :=
  EmptyBox.join 19 11560 case04llllrrrllllrl case04llllrrrllllrr

theorem case04llllrrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 2 23966) :=
  EmptyBox.join 5 26349 case04llllrrrlllll case04llllrrrllllr

theorem case04llllrrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) :=
  EmptyBox.join 2 23966 case04llllrrrllll case04llllrrrlllr

theorem case04llllrrrllrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 5 26988) 2 24280) :=
  EmptyBox.join 5 29937 case04llllrrrllrrll case04llllrrrllrrlr

theorem case04llllrrrllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) 5 26988) :=
  EmptyBox.join 2 24280 case04llllrrrllrrl case04llllrrrllrrr

theorem case04llllrrrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) 29 24755) :=
  EmptyBox.join 5 26988 case04llllrrrllrl case04llllrrrllrr

theorem case04llllrrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 28 80868) :=
  EmptyBox.join 29 24755 case04llllrrrlll case04llllrrrllr

theorem case04llllrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) :=
  EmptyBox.join 28 80868 case04llllrrrll case04llllrrrlr

theorem case04llllrrrrllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 3 27674) 19 11553) 28 69647) 5 22915) 20 10575) :=
  EmptyBox.join 4 16419 case04llllrrrrllllrll case04llllrrrrllllrlr

theorem case04llllrrrrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 3 27674) 19 11553) 28 69647) 5 22915) :=
  EmptyBox.join 20 10575 case04llllrrrrllllrl case04llllrrrrllllrr

theorem case04llllrrrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 3 27674) 19 11553) 28 69647) :=
  EmptyBox.join 5 22915 case04llllrrrrlllll case04llllrrrrllllr

theorem case04llllrrrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 3 27674) 19 11553) :=
  EmptyBox.join 28 69647 case04llllrrrrllll case04llllrrrrlllr

theorem case04llllrrrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 3 27674) :=
  EmptyBox.join 19 11553 case04llllrrrrlll case04llllrrrrllr

theorem case04llllrrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) :=
  EmptyBox.join 3 27674 case04llllrrrrll case04llllrrrrlr

theorem case04llllrrrrrlllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 28 67324) 29 21696) 2 21509) 5 30340) 19 8809) :=
  EmptyBox.join 5 28932 case04llllrrrrrllllllll case04llllrrrrrlllllllr

theorem case04llllrrrrrllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 28 67324) 29 21696) 2 21509) 5 30340) :=
  EmptyBox.join 19 8809 case04llllrrrrrlllllll case04llllrrrrrllllllr

theorem case04llllrrrrrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 28 67324) 29 21696) 2 21509) :=
  EmptyBox.join 5 30340 case04llllrrrrrllllll case04llllrrrrrlllllr

theorem case04llllrrrrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 28 67324) 29 21696) :=
  EmptyBox.join 2 21509 case04llllrrrrrlllll case04llllrrrrrllllr

theorem case04llllrrrrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 28 67324) :=
  EmptyBox.join 29 21696 case04llllrrrrrllll case04llllrrrrrlllr

theorem case04llllrrrrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) :=
  EmptyBox.join 28 67324 case04llllrrrrrlll case04llllrrrrrllr

theorem case04llllrrrrrlrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) 3 27672) 19 9628) 28 62602) :=
  EmptyBox.join 5 28932 case04llllrrrrrlrlllll case04llllrrrrrlrllllr

theorem case04llllrrrrrlrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) 3 27672) 19 9628) :=
  EmptyBox.join 28 62602 case04llllrrrrrlrllll case04llllrrrrrlrlllr

theorem case04llllrrrrrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) 3 27672) :=
  EmptyBox.join 19 9628 case04llllrrrrrlrlll case04llllrrrrrlrllr

theorem case04llllrrrrrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) :=
  EmptyBox.join 3 27672 case04llllrrrrrlrll case04llllrrrrrlrlr

theorem case04llllrrrrrlrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) 19 10736) 29 21608) :=
  EmptyBox.join 4 17636 case04llllrrrrrlrrlll case04llllrrrrrlrrllr

theorem case04llllrrrrrlrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) 19 10736) :=
  EmptyBox.join 29 21608 case04llllrrrrrlrrll case04llllrrrrrlrrlr

theorem case04llllrrrrrlrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) 5 30340) :=
  EmptyBox.join 19 10736 case04llllrrrrrlrrl case04llllrrrrrlrrr

theorem case04llllrrrrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 4 16737) :=
  EmptyBox.join 5 30340 case04llllrrrrrlrl case04llllrrrrrlrr

theorem case04llllrrrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) :=
  EmptyBox.join 4 16737 case04llllrrrrrll case04llllrrrrrlr

theorem case04llllrrrrrrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) 5 30340) :=
  EmptyBox.join 29 28078 case04llllrrrrrrlrl case04llllrrrrrrlrr

theorem case04llllrrrrrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) 28 59836) :=
  EmptyBox.join 5 30340 case04llllrrrrrrll case04llllrrrrrrlr

theorem case04llllrrrrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) 29 24755) :=
  EmptyBox.join 28 59836 case04llllrrrrrrl case04llllrrrrrrr

theorem case04llllrrrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) 5 26988) :=
  EmptyBox.join 29 24755 case04llllrrrrrl case04llllrrrrrr

theorem case04llllrrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) 4 14866) :=
  EmptyBox.join 5 26988 case04llllrrrrl case04llllrrrrr

theorem case04llllrrr : EmptyBox (config 16 4) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) 29 19027) :=
  EmptyBox.join 4 14866 case04llllrrrl case04llllrrrr

theorem case04llllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) 4 10767) :=
  EmptyBox.join 29 19027 case04llllrrl case04llllrrr

theorem case04llllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 5 19005) :=
  EmptyBox.join 4 10767 case04llllrl case04llllrr

theorem case04llll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) :=
  EmptyBox.join 5 19005 case04lllll case04llllr

theorem case04lllrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) 4 10767) :=
  EmptyBox.join 29 44208 case04lllrlrlrl case04lllrlrlrr

theorem case04lllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) 29 60148) :=
  EmptyBox.join 4 10767 case04lllrlrll case04lllrlrlr

theorem case04lllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) 5 19005) :=
  EmptyBox.join 29 60148 case04lllrlrl case04lllrlrr

theorem case04lllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) 2 28005) :=
  EmptyBox.join 5 19005 case04lllrll case04lllrlr

theorem case04lllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) 29 32666) :=
  EmptyBox.join 2 28005 case04lllrl case04lllrr

theorem case04lll : EmptyBox (config 16 4) (setHi (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) 20 19862) :=
  EmptyBox.join 29 32666 case04llll case04lllr

theorem case04ll : EmptyBox (config 16 4) (setHi (setHi (seed (config 16 4)) 29 76362) 4 18563) :=
  EmptyBox.join 20 19862 case04lll case04llr

theorem case04lrrlllrllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 11546) :=
  EmptyBox.join 5 26754 case04lrrlllrlllllll case04lrrlllrllllllr

theorem case04lrrlllrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) :=
  EmptyBox.join 20 11546 case04lrrlllrllllll case04lrrlllrlllllr

theorem case04lrrlllrllllrllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) 2 19644) :=
  EmptyBox.join 4 19694 case04lrrlllrllllrllrll case04lrrlllrllllrllrlr

theorem case04lrrlllrllllrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) 3 19756) :=
  EmptyBox.join 2 19644 case04lrrlllrllllrllrl case04lrrlllrllllrllrr

theorem case04lrrlllrllllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) :=
  EmptyBox.join 3 19756 case04lrrlllrllllrlll case04lrrlllrllllrllr

theorem case04lrrlllrllllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) 29 19376) :=
  EmptyBox.join 3 23081 case04lrrlllrllllrlrl case04lrrlllrllllrlrr

theorem case04lrrlllrllllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) 20 13342) :=
  EmptyBox.join 29 19376 case04lrrlllrllllrll case04lrrlllrllllrlr

theorem case04lrrlllrllllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) 5 29023) :=
  EmptyBox.join 20 13342 case04lrrlllrllllrl case04lrrlllrllllrr

theorem case04lrrlllrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) 28 73248) :=
  EmptyBox.join 5 29023 case04lrrlllrlllll case04lrrlllrllllr

theorem case04lrrlllrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 13016) :=
  EmptyBox.join 28 73248 case04lrrlllrllll case04lrrlllrlllr

theorem case04lrrlllrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) :=
  EmptyBox.join 19 13016 case04lrrlllrlll case04lrrlllrllr

theorem case04lrrlllrlrlrlrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) 28 69729) :=
  EmptyBox.join 29 19376 case04lrrlllrlrlrlrlll case04lrrlllrlrlrlrllr

theorem case04lrrlllrlrlrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) 4 22819) :=
  EmptyBox.join 28 69729 case04lrrlllrlrlrlrll case04lrrlllrlrlrlrlr

theorem case04lrrlllrlrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) 5 30861) :=
  EmptyBox.join 4 22819 case04lrrlllrlrlrlrl case04lrrlllrlrlrlrr

theorem case04lrrlllrlrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) 20 13302) :=
  EmptyBox.join 5 30861 case04lrrlllrlrlrll case04lrrlllrlrlrlr

theorem case04lrrlllrlrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) 5 28556) :=
  EmptyBox.join 20 13302 case04lrrlllrlrlrl case04lrrlllrlrlrr

theorem case04lrrlllrlrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) 19 12817) :=
  EmptyBox.join 5 28556 case04lrrlllrlrll case04lrrlllrlrlr

theorem case04lrrlllrlr : EmptyBox (config 16 4) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) 4 21257) :=
  EmptyBox.join 19 12817 case04lrrlllrlrl case04lrrlllrlrr

theorem case04lrrlllrl : EmptyBox (config 16 4) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) 29 32666) :=
  EmptyBox.join 4 21257 case04lrrlllrll case04lrrlllrlr

theorem case04lrrlllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 23851) :=
  EmptyBox.join 29 32666 case04lrrlllrl case04lrrlllrr

theorem case04lrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) :=
  EmptyBox.join 5 23851 case04lrrllll case04lrrlllr

theorem case04lrrllrrllllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) 28 65297) :=
  EmptyBox.join 4 26351 case04lrrllrrlllllll case04lrrllrrllllllr

theorem case04lrrllrrlllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) 4 28249) :=
  EmptyBox.join 28 65297 case04lrrllrrllllll case04lrrllrrlllllr

theorem case04lrrllrrllll : EmptyBox (config 16 4) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) 19 12351) :=
  EmptyBox.join 4 28249 case04lrrllrrlllll case04lrrllrrllllr

theorem case04lrrllrrlll : EmptyBox (config 16 4) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) 20 12699) :=
  EmptyBox.join 19 12351 case04lrrllrrllll case04lrrllrrlllr

theorem case04lrrllrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) 29 32666) :=
  EmptyBox.join 20 12699 case04lrrllrrlll case04lrrllrrllr

theorem case04lrrllrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) 3 23680) :=
  EmptyBox.join 29 32666 case04lrrllrrll case04lrrllrrlr

theorem case04lrrllrr : EmptyBox (config 16 4) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) 5 18840) :=
  EmptyBox.join 3 23680 case04lrrllrrl case04lrrllrrr

theorem case04lrrllr : EmptyBox (config 16 4) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) 4 24977) :=
  EmptyBox.join 5 18840 case04lrrllrl case04lrrllrr

theorem case04lrrll : EmptyBox (config 16 4) (setHi (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) 20 18705) :=
  EmptyBox.join 4 24977 case04lrrlll case04lrrllr

theorem case04lrrl : EmptyBox (config 16 4) (setHi (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) 3 27931) :=
  EmptyBox.join 20 18705 case04lrrll case04lrrlr

theorem case04lrr : EmptyBox (config 16 4) (setLo (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) 5 11536) :=
  EmptyBox.join 3 27931 case04lrrl case04lrrr

theorem case04lr : EmptyBox (config 16 4) (setLo (setHi (seed (config 16 4)) 29 76362) 4 18563) :=
  EmptyBox.join 5 11536 case04lrl case04lrr

theorem case04l : EmptyBox (config 16 4) (setHi (seed (config 16 4)) 29 76362) :=
  EmptyBox.join 4 18563 case04ll case04lr

theorem case04 : EmptyBox (config 16 4) (seed (config 16 4)) :=
  EmptyBox.join 29 76362 case04l case04r

theorem done04 : rejects (config 16 4) := EmptyBox.done case04

theorem case06llllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) 20 8018) :=
  EmptyBox.join 4 5753 case06llllllrll case06llllllrlr

theorem case06llllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 5 11023) :=
  EmptyBox.join 20 8018 case06llllllrl case06llllllrr

theorem case06llllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) :=
  EmptyBox.join 5 11023 case06lllllll case06llllllr

theorem case06lllllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) 5 7111) :=
  EmptyBox.join 4 13765 case06lllllrlrl case06lllllrlrr

theorem case06lllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) 3 26829) :=
  EmptyBox.join 5 7111 case06lllllrll case06lllllrlr

theorem case06lllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) 4 9971) :=
  EmptyBox.join 3 26829 case06lllllrl case06lllllrr

theorem case06lllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 19 14938) :=
  EmptyBox.join 4 9971 case06llllll case06lllllr

theorem case06llll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) :=
  EmptyBox.join 19 14938 case06lllll case06llllr

theorem case06lllrllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 29 21086) 29 32722) :=
  EmptyBox.join 5 26972 case06lllrllrll case06lllrllrlr

theorem case06lllrllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 29 21086) :=
  EmptyBox.join 29 32722 case06lllrllrl case06lllrllrr

theorem case06lllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) :=
  EmptyBox.join 29 21086 case06lllrlll case06lllrllr

theorem case06lllrlrlllllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 20 10121) 29 16540) :=
  EmptyBox.join 5 23635 case06lllrlrlllllllrl case06lllrlrlllllllrr

theorem case06lllrlrlllllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 20 10121) :=
  EmptyBox.join 29 16540 case06lllrlrllllllll case06lllrlrlllllllr

theorem case06lllrlrllllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) :=
  EmptyBox.join 20 10121 case06lllrlrlllllll case06lllrlrllllllr

theorem case06lllrlrlllllrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) 20 8946) :=
  EmptyBox.join 4 15905 case06lllrlrlllllrllll case06lllrlrlllllrlllr

theorem case06lllrlrlllllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) :=
  EmptyBox.join 20 8946 case06lllrlrlllllrlll case06lllrlrlllllrllr

theorem case06lllrlrlllllrlrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) 20 10913) 4 15905) 1 25538) :=
  EmptyBox.join 5 25109 case06lllrlrlllllrlrlrll case06lllrlrlllllrlrlrlr

theorem case06lllrlrlllllrlrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) 20 10913) 4 15905) :=
  EmptyBox.join 1 25538 case06lllrlrlllllrlrlrl case06lllrlrlllllrlrlrr

theorem case06lllrlrlllllrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) 20 10913) :=
  EmptyBox.join 4 15905 case06lllrlrlllllrlrll case06lllrlrlllllrlrlr

theorem case06lllrlrlllllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) 5 23162) :=
  EmptyBox.join 20 10913 case06lllrlrlllllrlrl case06lllrlrlllllrlrr

theorem case06lllrlrlllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 19 9268) :=
  EmptyBox.join 5 23162 case06lllrlrlllllrll case06lllrlrlllllrlr

theorem case06lllrlrlllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) :=
  EmptyBox.join 19 9268 case06lllrlrlllllrl case06lllrlrlllllrr

theorem case06lllrlrlllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) :=
  EmptyBox.join 4 13661 case06lllrlrllllll case06lllrlrlllllr

theorem case06lllrlrllllrrrlllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) 19 10113) 1 25887) 29 16540) 20 11396) :=
  EmptyBox.join 29 22558 case06lllrlrllllrrrlllrll case06lllrlrllllrrrlllrlr

theorem case06lllrlrllllrrrlllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) 19 10113) 1 25887) 29 16540) :=
  EmptyBox.join 20 11396 case06lllrlrllllrrrlllrl case06lllrlrllllrrrlllrr

theorem case06lllrlrllllrrrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) 19 10113) 1 25887) :=
  EmptyBox.join 29 16540 case06lllrlrllllrrrllll case06lllrlrllllrrrlllr

theorem case06lllrlrllllrrrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) 19 10113) :=
  EmptyBox.join 1 25887 case06lllrlrllllrrrlll case06lllrlrllllrrrllr

theorem case06lllrlrllllrrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) :=
  EmptyBox.join 19 10113 case06lllrlrllllrrrll case06lllrlrllllrrrlr

theorem case06lllrlrllllrrrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) 19 11114) :=
  EmptyBox.join 20 6977 case06lllrlrllllrrrrll case06lllrlrllllrrrrlr

theorem case06lllrlrllllrrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) 5 30340) :=
  EmptyBox.join 19 11114 case06lllrlrllllrrrrl case06lllrlrllllrrrrr

theorem case06lllrlrllllrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) 4 15905) :=
  EmptyBox.join 5 30340 case06lllrlrllllrrrl case06lllrlrllllrrrr

theorem case06lllrlrllllrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) 4 13661) :=
  EmptyBox.join 4 15905 case06lllrlrllllrrl case06lllrlrllllrrr

theorem case06lllrlrllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) 5 26988) :=
  EmptyBox.join 4 13661 case06lllrlrllllrl case06lllrlrllllrr

theorem case06lllrlrllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) 2 24606) :=
  EmptyBox.join 5 26988 case06lllrlrlllll case06lllrlrllllr

theorem case06lllrlrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 28 87063) :=
  EmptyBox.join 2 24606 case06lllrlrllll case06lllrlrlllr

theorem case06lllrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) :=
  EmptyBox.join 28 87063 case06lllrlrlll case06lllrlrllr

theorem case06lllrlrlrlllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) 4 13661) 19 12094) :=
  EmptyBox.join 4 15905 case06lllrlrlrlllrll case06lllrlrlrlllrlr

theorem case06lllrlrlrlllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) 4 13661) :=
  EmptyBox.join 19 12094 case06lllrlrlrlllrl case06lllrlrlrlllrr

theorem case06lllrlrlrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) :=
  EmptyBox.join 4 13661 case06lllrlrlrllll case06lllrlrlrlllr

theorem case06lllrlrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) :=
  EmptyBox.join 29 36602 case06lllrlrlrlll case06lllrlrlrllr

theorem case06lllrlrlrlrllrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) 28 78368) 4 13661) 4 15905) :=
  EmptyBox.join 5 29607 case06lllrlrlrlrllrrl case06lllrlrlrlrllrrr

theorem case06lllrlrlrlrllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) 28 78368) 4 13661) :=
  EmptyBox.join 4 15905 case06lllrlrlrlrllrl case06lllrlrlrlrllrr

theorem case06lllrlrlrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) 28 78368) :=
  EmptyBox.join 4 13661 case06lllrlrlrlrlll case06lllrlrlrlrllr

theorem case06lllrlrlrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) 29 36602) :=
  EmptyBox.join 28 78368 case06lllrlrlrlrll case06lllrlrlrlrlr

theorem case06lllrlrlrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) 5 26494) :=
  EmptyBox.join 29 36602 case06lllrlrlrlrl case06lllrlrlrlrr

theorem case06lllrlrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) 2 24856) :=
  EmptyBox.join 5 26494 case06lllrlrlrll case06lllrlrlrlr

theorem case06lllrlrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 29 27776) :=
  EmptyBox.join 2 24856 case06lllrlrlrl case06lllrlrlrr

theorem case06lllrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) :=
  EmptyBox.join 29 27776 case06lllrlrll case06lllrlrlr

theorem case06lllrlrrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 28 85019) 2 26421) :=
  EmptyBox.join 20 6977 case06lllrlrrlll case06lllrlrrllr

theorem case06lllrlrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) 28 85019) :=
  EmptyBox.join 2 26421 case06lllrlrrll case06lllrlrrlr

theorem case06lllrlrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) 3 25845) :=
  EmptyBox.join 28 85019 case06lllrlrrl case06lllrlrrr

theorem case06lllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) 4 9792) :=
  EmptyBox.join 3 25845 case06lllrlrl case06lllrlrr

theorem case06lllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) 20 15905) :=
  EmptyBox.join 4 9792 case06lllrll case06lllrlr

theorem case06lllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) 5 19005) :=
  EmptyBox.join 20 15905 case06lllrl case06lllrr

theorem case06lll : EmptyBox (config 16 6) (setHi (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) 29 48790) :=
  EmptyBox.join 5 19005 case06llll case06lllr

theorem case06ll : EmptyBox (config 16 6) (setHi (setHi (seed (config 16 6)) 20 22212) 4 19005) :=
  EmptyBox.join 29 48790 case06lll case06llr

theorem case06lrrllllllrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) 4 21661) 5 29885) :=
  EmptyBox.join 5 27861 case06lrrllllllrlrlll case06lrrllllllrlrllr

theorem case06lrrllllllrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) 4 21661) :=
  EmptyBox.join 5 29885 case06lrrllllllrlrll case06lrrllllllrlrlr

theorem case06lrrllllllrlrrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) 4 21661) 5 29403) 4 23201) :=
  EmptyBox.join 5 31060 case06lrrllllllrlrrrll case06lrrllllllrlrrrlr

theorem case06lrrllllllrlrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) 4 21661) 5 29403) :=
  EmptyBox.join 4 23201 case06lrrllllllrlrrrl case06lrrllllllrlrrrr

theorem case06lrrllllllrlrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) 4 21661) :=
  EmptyBox.join 5 29403 case06lrrllllllrlrrl case06lrrllllllrlrrr

theorem case06lrrllllllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) 5 25953) :=
  EmptyBox.join 4 21661 case06lrrllllllrlrl case06lrrllllllrlrr

theorem case06lrrllllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) 19 10210) :=
  EmptyBox.join 5 25953 case06lrrllllllrll case06lrrllllllrlr

theorem case06lrrllllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 5 17050) :=
  EmptyBox.join 19 10210 case06lrrllllllrl case06lrrllllllrr

theorem case06lrrllllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) :=
  EmptyBox.join 5 17050 case06lrrlllllll case06lrrllllllr

theorem case06lrrlllllrlrllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 19 10746) 28 64818) :=
  EmptyBox.join 5 26574 case06lrrlllllrlrlllll case06lrrlllllrlrllllr

theorem case06lrrlllllrlrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 19 10746) :=
  EmptyBox.join 28 64818 case06lrrlllllrlrllll case06lrrlllllrlrlllr

theorem case06lrrlllllrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) :=
  EmptyBox.join 19 10746 case06lrrlllllrlrlll case06lrrlllllrlrllr

theorem case06lrrlllllrlrlrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 28 64015) 29 26473) :=
  EmptyBox.join 5 31080 case06lrrlllllrlrlrlll case06lrrlllllrlrlrllr

theorem case06lrrlllllrlrlrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 28 64015) 29 26473) 1 25611) :=
  EmptyBox.join 5 30930 case06lrrlllllrlrlrlrll case06lrrlllllrlrlrlrlr

theorem case06lrrlllllrlrlrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 28 64015) 29 26473) :=
  EmptyBox.join 1 25611 case06lrrlllllrlrlrlrl case06lrrlllllrlrlrlrr

theorem case06lrrlllllrlrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) 28 64015) :=
  EmptyBox.join 29 26473 case06lrrlllllrlrlrll case06lrrlllllrlrlrlr

theorem case06lrrlllllrlrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) 5 28848) :=
  EmptyBox.join 28 64015 case06lrrlllllrlrlrl case06lrrlllllrlrlrr

theorem case06lrrlllllrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) :=
  EmptyBox.join 5 28848 case06lrrlllllrlrll case06lrrlllllrlrlr

theorem case06lrrlllllrlrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) 29 30454) :=
  EmptyBox.join 5 28848 case06lrrlllllrlrrl case06lrrlllllrlrrr

theorem case06lrrlllllrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 23434) :=
  EmptyBox.join 29 30454 case06lrrlllllrlrl case06lrrlllllrlrr

theorem case06lrrlllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) :=
  EmptyBox.join 5 23434 case06lrrlllllrll case06lrrlllllrlr

theorem case06lrrlllllrrrrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 1 25887) :=
  EmptyBox.join 29 31099 case06lrrlllllrrrrlll case06lrrlllllrrrrllr

theorem case06lrrlllllrrrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) :=
  EmptyBox.join 1 25887 case06lrrlllllrrrrll case06lrrlllllrrrrlr

theorem case06lrrlllllrrrrrlllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) 4 23212) 19 13237) 29 27450) :=
  EmptyBox.join 1 25283 case06lrrlllllrrrrrlllrl case06lrrlllllrrrrrlllrr

theorem case06lrrlllllrrrrrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) 4 23212) 19 13237) :=
  EmptyBox.join 29 27450 case06lrrlllllrrrrrllll case06lrrlllllrrrrrlllr

theorem case06lrrlllllrrrrrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) 4 23212) :=
  EmptyBox.join 19 13237 case06lrrlllllrrrrrlll case06lrrlllllrrrrrllr

theorem case06lrrlllllrrrrrlrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) 4 23212) 1 27153) :=
  EmptyBox.join 3 22042 case06lrrlllllrrrrrlrll case06lrrlllllrrrrrlrlr

theorem case06lrrlllllrrrrrlr : EmptyBox (config 16 6) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) 4 23212) :=
  EmptyBox.join 1 27153 case06lrrlllllrrrrrlrl case06lrrlllllrrrrrlrr

theorem case06lrrlllllrrrrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) 29 32780) :=
  EmptyBox.join 4 23212 case06lrrlllllrrrrrll case06lrrlllllrrrrrlr

theorem case06lrrlllllrrrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) 5 30034) :=
  EmptyBox.join 29 32780 case06lrrlllllrrrrrl case06lrrlllllrrrrrr

theorem case06lrrlllllrrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) 5 26259) :=
  EmptyBox.join 5 30034 case06lrrlllllrrrrl case06lrrlllllrrrrr

theorem case06lrrlllllrrr : EmptyBox (config 16 6) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) 5 17270) :=
  EmptyBox.join 5 26259 case06lrrlllllrrrl case06lrrlllllrrrr

theorem case06lrrlllllrr : EmptyBox (config 16 6) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) 4 21680) :=
  EmptyBox.join 5 17270 case06lrrlllllrrl case06lrrlllllrrr

theorem case06lrrlllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) 29 23591) :=
  EmptyBox.join 4 21680 case06lrrlllllrl case06lrrlllllrr

theorem case06lrrlllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 20 15056) :=
  EmptyBox.join 29 23591 case06lrrllllll case06lrrlllllr

theorem case06lrrllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) :=
  EmptyBox.join 20 15056 case06lrrlllll case06lrrllllr

theorem case06lrrlllrllllrlllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) 29 33069) 19 13256) 28 58162) 5 21208) 4 28453) :=
  EmptyBox.join 29 27572 case06lrrlllrllllrlllrll case06lrrlllrllllrlllrlr

theorem case06lrrlllrllllrlllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) 29 33069) 19 13256) 28 58162) 5 21208) :=
  EmptyBox.join 4 28453 case06lrrlllrllllrlllrl case06lrrlllrllllrlllrr

theorem case06lrrlllrllllrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) 29 33069) 19 13256) 28 58162) :=
  EmptyBox.join 5 21208 case06lrrlllrllllrllll case06lrrlllrllllrlllr

theorem case06lrrlllrllllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) 29 33069) 19 13256) :=
  EmptyBox.join 28 58162 case06lrrlllrllllrlll case06lrrlllrllllrllr

theorem case06lrrlllrllllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) 29 33069) :=
  EmptyBox.join 19 13256 case06lrrlllrllllrll case06lrrlllrllllrlr

theorem case06lrrlllrllllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) 29 23591) :=
  EmptyBox.join 29 33069 case06lrrlllrllllrl case06lrrlllrllllrr

theorem case06lrrlllrllll : EmptyBox (config 16 6) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) 3 20326) :=
  EmptyBox.join 29 23591 case06lrrlllrlllll case06lrrlllrllllr

theorem case06lrrlllrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) 3 23180) :=
  EmptyBox.join 3 20326 case06lrrlllrllll case06lrrlllrlllr

theorem case06lrrlllrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) 20 14936) :=
  EmptyBox.join 3 23180 case06lrrlllrlll case06lrrlllrllr

theorem case06lrrlllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) 1 25776) :=
  EmptyBox.join 20 14936 case06lrrlllrll case06lrrlllrlr

theorem case06lrrlllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 4 25328) :=
  EmptyBox.join 1 25776 case06lrrlllrl case06lrrlllrr

theorem case06lrrlll : EmptyBox (config 16 6) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) :=
  EmptyBox.join 4 25328 case06lrrllll case06lrrlllr

theorem case06lrrllrl : EmptyBox (config 16 6) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) 20 12862) :=
  EmptyBox.join 4 24785 case06lrrllrll case06lrrllrlr

theorem case06lrrllr : EmptyBox (config 16 6) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) 29 39932) :=
  EmptyBox.join 20 12862 case06lrrllrl case06lrrllrr

theorem case06lrrll : EmptyBox (config 16 6) (setHi (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) 3 26139) :=
  EmptyBox.join 29 39932 case06lrrlll case06lrrllr

theorem case06lrrl : EmptyBox (config 16 6) (setHi (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) 29 72006) :=
  EmptyBox.join 3 26139 case06lrrll case06lrrlr

theorem case06lrr : EmptyBox (config 16 6) (setLo (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) 5 10543) :=
  EmptyBox.join 29 72006 case06lrrl case06lrrr

theorem case06lr : EmptyBox (config 16 6) (setLo (setHi (seed (config 16 6)) 20 22212) 4 19005) :=
  EmptyBox.join 5 10543 case06lrl case06lrr

theorem case06l : EmptyBox (config 16 6) (setHi (seed (config 16 6)) 20 22212) :=
  EmptyBox.join 4 19005 case06ll case06lr

theorem case06 : EmptyBox (config 16 6) (seed (config 16 6)) :=
  EmptyBox.join 20 22212 case06l case06r

theorem done06 : rejects (config 16 6) := EmptyBox.done case06

theorem case07lllllllrr : EmptyBox (config 16 7) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) 2 23943) 20 9116) 29 80804) 5 7982) 4 10220) :=
  EmptyBox.join 2 20768 case07lllllllrrl case07lllllllrrr

theorem case07lllllllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) 2 23943) 20 9116) 29 80804) 5 7982) :=
  EmptyBox.join 4 10220 case07lllllllrl case07lllllllrr

theorem case07lllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) 2 23943) 20 9116) 29 80804) :=
  EmptyBox.join 5 7982 case07llllllll case07lllllllr

theorem case07llllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) 2 23943) 20 9116) :=
  EmptyBox.join 29 80804 case07lllllll case07llllllr

theorem case07lllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) 2 23943) :=
  EmptyBox.join 20 9116 case07llllll case07lllllr

theorem case07llll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) 4 19005) :=
  EmptyBox.join 2 23943 case07lllll case07llllr

theorem case07lll : EmptyBox (config 16 7) (setHi (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) 20 15365) :=
  EmptyBox.join 4 19005 case07llll case07lllr

theorem case07ll : EmptyBox (config 16 7) (setHi (setHi (seed (config 16 7)) 20 21434) 5 19005) :=
  EmptyBox.join 20 15365 case07lll case07llr

theorem case07lrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) :=
  EmptyBox.join 2 25887 case07lrllll case07lrlllr

theorem case07lrllrllllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 3 23892) 2 21896) 28 78906) 19 14405) 20 9299) :=
  EmptyBox.join 2 19581 case07lrllrlllllllll case07lrllrllllllllr

theorem case07lrllrlllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 3 23892) 2 21896) 28 78906) 19 14405) :=
  EmptyBox.join 20 9299 case07lrllrllllllll case07lrllrlllllllr

theorem case07lrllrllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 3 23892) 2 21896) 28 78906) :=
  EmptyBox.join 19 14405 case07lrllrlllllll case07lrllrllllllr

theorem case07lrllrlllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 3 23892) 2 21896) :=
  EmptyBox.join 28 78906 case07lrllrllllll case07lrllrlllllr

theorem case07lrllrllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 3 23892) :=
  EmptyBox.join 2 21896 case07lrllrlllll case07lrllrllllr

theorem case07lrllrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) :=
  EmptyBox.join 3 23892 case07lrllrllll case07lrllrlllr

theorem case07lrllrllrlrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 20 13655) 29 28728) 3 24314) 2 21896) 3 21898) :=
  EmptyBox.join 5 28213 case07lrllrllrlrllll case07lrllrllrlrlllr

theorem case07lrllrllrlrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 20 13655) 29 28728) 3 24314) 2 21896) :=
  EmptyBox.join 3 21898 case07lrllrllrlrlll case07lrllrllrlrllr

theorem case07lrllrllrlrl : EmptyBox (config 16 7) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 20 13655) 29 28728) 3 24314) :=
  EmptyBox.join 2 21896 case07lrllrllrlrll case07lrllrllrlrlr

theorem case07lrllrllrlr : EmptyBox (config 16 7) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 20 13655) 29 28728) :=
  EmptyBox.join 3 24314 case07lrllrllrlrl case07lrllrllrlrr

theorem case07lrllrllrl : EmptyBox (config 16 7) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) 20 13655) :=
  EmptyBox.join 29 28728 case07lrllrllrll case07lrllrllrlr

theorem case07lrllrllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) 5 24914) :=
  EmptyBox.join 20 13655 case07lrllrllrl case07lrllrllrr

theorem case07lrllrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) 2 25887) :=
  EmptyBox.join 5 24914 case07lrllrlll case07lrllrllr

theorem case07lrllrl : EmptyBox (config 16 7) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) 3 27998) :=
  EmptyBox.join 2 25887 case07lrllrll case07lrllrlr

theorem case07lrllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) 4 11023) :=
  EmptyBox.join 3 27998 case07lrllrl case07lrllrr

theorem case07lrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 48790) :=
  EmptyBox.join 4 11023 case07lrlll case07lrllr

theorem case07lrl : EmptyBox (config 16 7) (setHi (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) :=
  EmptyBox.join 29 48790 case07lrll case07lrlr

theorem case07lrrlllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 2 21448) 19 10279) :=
  EmptyBox.join 4 24785 case07lrrllllllll case07lrrlllllllr

theorem case07lrrllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 2 21448) :=
  EmptyBox.join 19 10279 case07lrrlllllll case07lrrllllllr

theorem case07lrrlllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) :=
  EmptyBox.join 2 21448 case07lrrllllll case07lrrlllllr

theorem case07lrrllllrlllllrr : EmptyBox (config 16 7) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) 3 21366) 28 70678) 19 10279) 5 28633) 29 21434) :=
  EmptyBox.join 2 19783 case07lrrllllrlllllrrl case07lrrllllrlllllrrr

theorem case07lrrllllrlllllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) 3 21366) 28 70678) 19 10279) 5 28633) :=
  EmptyBox.join 29 21434 case07lrrllllrlllllrl case07lrrllllrlllllrr

theorem case07lrrllllrlllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) 3 21366) 28 70678) 19 10279) :=
  EmptyBox.join 5 28633 case07lrrllllrllllll case07lrrllllrlllllr

theorem case07lrrllllrllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) 3 21366) 28 70678) :=
  EmptyBox.join 19 10279 case07lrrllllrlllll case07lrrllllrllllr

theorem case07lrrllllrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) 3 21366) :=
  EmptyBox.join 28 70678 case07lrrllllrllll case07lrrllllrlllr

theorem case07lrrllllrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22245) :=
  EmptyBox.join 3 21366 case07lrrllllrlll case07lrrllllrllr

theorem case07lrrllllrl : EmptyBox (config 16 7) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) :=
  EmptyBox.join 2 22245 case07lrrllllrll case07lrrllllrlr

theorem case07lrrllllrrlllllllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) 19 10279) 4 28138) 28 64233) 3 19114) 5 28633) :=
  EmptyBox.join 20 4480 case07lrrllllrrlllllllrl case07lrrllllrrlllllllrr

theorem case07lrrllllrrlllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) 19 10279) 4 28138) 28 64233) 3 19114) :=
  EmptyBox.join 5 28633 case07lrrllllrrllllllll case07lrrllllrrlllllllr

theorem case07lrrllllrrllllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) 19 10279) 4 28138) 28 64233) :=
  EmptyBox.join 3 19114 case07lrrllllrrlllllll case07lrrllllrrllllllr

theorem case07lrrllllrrlllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) 19 10279) 4 28138) :=
  EmptyBox.join 28 64233 case07lrrllllrrllllll case07lrrllllrrlllllr

theorem case07lrrllllrrllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) 19 10279) :=
  EmptyBox.join 4 28138 case07lrrllllrrlllll case07lrrllllrrllllr

theorem case07lrrllllrrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) 1 26116) :=
  EmptyBox.join 19 10279 case07lrrllllrrllll case07lrrllllrrlllr

theorem case07lrrllllrrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) 2 19796) :=
  EmptyBox.join 1 26116 case07lrrllllrrlll case07lrrllllrrllr

theorem case07lrrllllrrl : EmptyBox (config 16 7) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) 2 22266) :=
  EmptyBox.join 2 19796 case07lrrllllrrll case07lrrllllrrlr

theorem case07lrrllllrr : EmptyBox (config 16 7) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) 4 24785) :=
  EmptyBox.join 2 22266 case07lrrllllrrl case07lrrllllrrr

theorem case07lrrllllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 5 25639) :=
  EmptyBox.join 4 24785 case07lrrllllrl case07lrrllllrr

theorem case07lrrllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) :=
  EmptyBox.join 5 25639 case07lrrlllll case07lrrllllr

theorem case07lrrlllrllll : EmptyBox (config 16 7) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 28 62741) 4 24785) 2 20630) 3 20633) :=
  EmptyBox.join 5 24785 case07lrrlllrlllll case07lrrlllrllllr

theorem case07lrrlllrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 28 62741) 4 24785) 2 20630) :=
  EmptyBox.join 3 20633 case07lrrlllrllll case07lrrlllrlllr

theorem case07lrrlllrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 28 62741) 4 24785) :=
  EmptyBox.join 2 20630 case07lrrlllrlll case07lrrlllrllr

theorem case07lrrlllrl : EmptyBox (config 16 7) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) 28 62741) :=
  EmptyBox.join 4 24785 case07lrrlllrll case07lrrlllrlr

theorem case07lrrlllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) 29 36213) :=
  EmptyBox.join 28 62741 case07lrrlllrl case07lrrlllrr

theorem case07lrrlll : EmptyBox (config 16 7) (setHi (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) :=
  EmptyBox.join 29 36213 case07lrrllll case07lrrlllr

theorem case07lrrllr : EmptyBox (config 16 7) (setLo (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) 20 9299) :=
  EmptyBox.join 4 25983 case07lrrllrl case07lrrllrr

theorem case07lrrll : EmptyBox (config 16 7) (setHi (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) 2 26490) :=
  EmptyBox.join 20 9299 case07lrrlll case07lrrllr

theorem case07lrrl : EmptyBox (config 16 7) (setHi (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) 29 72344) :=
  EmptyBox.join 2 26490 case07lrrll case07lrrlr

theorem case07lrr : EmptyBox (config 16 7) (setLo (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) 4 19005) :=
  EmptyBox.join 29 72344 case07lrrl case07lrrr

theorem case07lr : EmptyBox (config 16 7) (setLo (setHi (seed (config 16 7)) 20 21434) 5 19005) :=
  EmptyBox.join 4 19005 case07lrl case07lrr

theorem case07l : EmptyBox (config 16 7) (setHi (seed (config 16 7)) 20 21434) :=
  EmptyBox.join 5 19005 case07ll case07lr

theorem case07 : EmptyBox (config 16 7) (seed (config 16 7)) :=
  EmptyBox.join 20 21434 case07l case07r

theorem done07 : rejects (config 16 7) := EmptyBox.done case07

theorem case11llllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 29 74415) 3 9447) 20 5699) :=
  EmptyBox.join 5 5989 case11llllllrll case11llllllrlr

theorem case11llllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 29 74415) 3 9447) :=
  EmptyBox.join 20 5699 case11llllllrl case11llllllrr

theorem case11llllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 29 74415) :=
  EmptyBox.join 3 9447 case11lllllll case11llllllr

theorem case11lllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) :=
  EmptyBox.join 29 74415 case11llllll case11lllllr

theorem case11llllrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 4998) :=
  EmptyBox.join 5 6393 case11llllrrlll case11llllrrllr

theorem case11llllrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) :=
  EmptyBox.join 20 4998 case11llllrrll case11llllrrlr

theorem case11llllrrrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) 5 6393) :=
  EmptyBox.join 2 27256 case11llllrrrllrl case11llllrrrllrr

theorem case11llllrrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) :=
  EmptyBox.join 5 6393 case11llllrrrlll case11llllrrrllr

theorem case11llllrrrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) 29 78148) 5 6393) 2 27256) :=
  EmptyBox.join 4 9078 case11llllrrrlrlrrl case11llllrrrlrlrrr

theorem case11llllrrrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) 29 78148) 5 6393) :=
  EmptyBox.join 2 27256 case11llllrrrlrlrl case11llllrrrlrlrr

theorem case11llllrrrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) 29 78148) :=
  EmptyBox.join 5 6393 case11llllrrrlrll case11llllrrrlrlr

theorem case11llllrrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) 29 48790) :=
  EmptyBox.join 29 78148 case11llllrrrlrl case11llllrrrlrr

theorem case11llllrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) 20 6415) :=
  EmptyBox.join 29 48790 case11llllrrrll case11llllrrrlr

theorem case11llllrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) 4 6393) :=
  EmptyBox.join 20 6415 case11llllrrrl case11llllrrrr

theorem case11llllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) 3 9503) :=
  EmptyBox.join 4 6393 case11llllrrl case11llllrrr

theorem case11llllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 2 23265) :=
  EmptyBox.join 3 9503 case11llllrl case11llllrr

theorem case11llll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 2 23265 case11lllll case11llllr

theorem case11lllrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) 29 48790) 29 24286) 2 23265) :=
  EmptyBox.join 29 34578 case11lllrllrll case11lllrllrlr

theorem case11lllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) 29 48790) 29 24286) :=
  EmptyBox.join 2 23265 case11lllrllrl case11lllrllrr

theorem case11lllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) 29 48790) :=
  EmptyBox.join 29 24286 case11lllrlll case11lllrllr

theorem case11lllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) 20 9835) :=
  EmptyBox.join 29 48790 case11lllrll case11lllrlr

theorem case11lllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 4 11023) :=
  EmptyBox.join 20 9835 case11lllrl case11lllrr

theorem case11lll : EmptyBox (config 16 11) (setHi (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 4 11023 case11llll case11lllr

theorem case11llrlrlrlrllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) 3 11011) :=
  EmptyBox.join 2 28110 case11llrlrlrlrllrlrl case11llrlrlrlrllrlrr

theorem case11llrlrlrlrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) 29 87501) :=
  EmptyBox.join 3 11011 case11llrlrlrlrllrll case11llrlrlrlrllrlr

theorem case11llrlrlrlrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) 29 48790) :=
  EmptyBox.join 29 87501 case11llrlrlrlrllrl case11llrlrlrlrllrr

theorem case11llrlrlrlrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) 28 60911) :=
  EmptyBox.join 29 48790 case11llrlrlrlrlll case11llrlrlrlrllr

theorem case11llrlrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) 20 7850) :=
  EmptyBox.join 28 60911 case11llrlrlrlrll case11llrlrlrlrlr

theorem case11llrlrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) 2 24737) :=
  EmptyBox.join 20 7850 case11llrlrlrlrl case11llrlrlrlrr

theorem case11llrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) 28 89128) :=
  EmptyBox.join 2 24737 case11llrlrlrll case11llrlrlrlr

theorem case11llrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 4 4645) :=
  EmptyBox.join 28 89128 case11llrlrlrl case11llrlrlrr

theorem case11llrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) :=
  EmptyBox.join 4 4645 case11llrlrll case11llrlrlr

theorem case11llrlrrlllllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) 3 11524) :=
  EmptyBox.join 2 20375 case11llrlrrlllllllrl case11llrlrrlllllllrr

theorem case11llrlrrlllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) 20 7104) :=
  EmptyBox.join 3 11524 case11llrlrrllllllll case11llrlrrlllllllr

theorem case11llrlrrllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 14874) :=
  EmptyBox.join 20 7104 case11llrlrrlllllll case11llrlrrllllllr

theorem case11llrlrrlllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) :=
  EmptyBox.join 5 14874 case11llrlrrllllll case11llrlrrlllllr

theorem case11llrlrrllllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) 29 28728) :=
  EmptyBox.join 2 27256 case11llrlrrllllrllrl case11llrlrrllllrllrr

theorem case11llrlrrllllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 20 8659) :=
  EmptyBox.join 29 28728 case11llrlrrllllrlll case11llrlrrllllrllr

theorem case11llrlrrllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) :=
  EmptyBox.join 20 8659 case11llrlrrllllrll case11llrlrrllllrlr

theorem case11llrlrrllllrrrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) 29 28728) :=
  EmptyBox.join 2 24941 case11llrlrrllllrrrllrl case11llrlrrllllrrrllrr

theorem case11llrlrrllllrrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) 2 27256) :=
  EmptyBox.join 29 28728 case11llrlrrllllrrrlll case11llrlrrllllrrrllr

theorem case11llrlrrllllrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) 20 9023) :=
  EmptyBox.join 2 27256 case11llrlrrllllrrrll case11llrlrrllllrrrlr

theorem case11llrlrrllllrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) 3 10326) :=
  EmptyBox.join 20 9023 case11llrlrrllllrrrl case11llrlrrllllrrrr

theorem case11llrlrrllllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) 5 15653) :=
  EmptyBox.join 3 10326 case11llrlrrllllrrl case11llrlrrllllrrr

theorem case11llrlrrllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) 2 23265) :=
  EmptyBox.join 5 15653 case11llrlrrllllrl case11llrlrrllllrr

theorem case11llrlrrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) 19 13817) :=
  EmptyBox.join 2 23265 case11llrlrrlllll case11llrlrrllllr

theorem case11llrlrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 28 80500) :=
  EmptyBox.join 19 13817 case11llrlrrllll case11llrlrrlllr

theorem case11llrlrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) :=
  EmptyBox.join 28 80500 case11llrlrrlll case11llrlrrllr

theorem case11llrlrrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 29 27992) :=
  EmptyBox.join 2 23265 case11llrlrrlrlrl case11llrlrrlrlrr

theorem case11llrlrrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) :=
  EmptyBox.join 29 27992 case11llrlrrlrll case11llrlrrlrlr

theorem case11llrlrrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) 3 8809) :=
  EmptyBox.join 2 23265 case11llrlrrlrrrl case11llrlrrlrrrr

theorem case11llrlrrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) 5 15653) :=
  EmptyBox.join 3 8809 case11llrlrrlrrl case11llrlrrlrrr

theorem case11llrlrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 4 15653) :=
  EmptyBox.join 5 15653 case11llrlrrlrl case11llrlrrlrr

theorem case11llrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) :=
  EmptyBox.join 4 15653 case11llrlrrll case11llrlrrlr

theorem case11llrlrrrlrrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) 20 8425) :=
  EmptyBox.join 5 15653 case11llrlrrrlrrllll case11llrlrrrlrrlllr

theorem case11llrlrrrlrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) 4 15573) :=
  EmptyBox.join 20 8425 case11llrlrrrlrrlll case11llrlrrrlrrllr

theorem case11llrlrrrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) 29 66333) :=
  EmptyBox.join 4 15573 case11llrlrrrlrrll case11llrlrrrlrrlr

theorem case11llrlrrrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) 3 11524) :=
  EmptyBox.join 29 66333 case11llrlrrrlrrl case11llrlrrrlrrr

theorem case11llrlrrrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) 2 24967) :=
  EmptyBox.join 3 11524 case11llrlrrrlrl case11llrlrrrlrr

theorem case11llrlrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) 29 90559) :=
  EmptyBox.join 2 24967 case11llrlrrrll case11llrlrrrlr

theorem case11llrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) 29 48790) :=
  EmptyBox.join 29 90559 case11llrlrrrl case11llrlrrrr

theorem case11llrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) 4 11023) :=
  EmptyBox.join 29 48790 case11llrlrrl case11llrlrrr

theorem case11llrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) 3 4812) :=
  EmptyBox.join 4 11023 case11llrlrl case11llrlrr

theorem case11llrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) 20 12803) :=
  EmptyBox.join 3 4812 case11llrll case11llrlr

theorem case11llr : EmptyBox (config 16 11) (setLo (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) 5 11023) :=
  EmptyBox.join 20 12803 case11llrl case11llrr

theorem case11ll : EmptyBox (config 16 11) (setHi (setHi (seed (config 16 11)) 5 19005) 4 19005) :=
  EmptyBox.join 5 11023 case11lll case11llr

theorem case11lrlllrlllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) 3 5171) :=
  EmptyBox.join 5 15653 case11lrlllrlllrlrl case11lrlllrlllrlrr

theorem case11lrlllrlllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) 4 23187) :=
  EmptyBox.join 3 5171 case11lrlllrlllrll case11lrlllrlllrlr

theorem case11lrlllrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) 29 19779) :=
  EmptyBox.join 4 23187 case11lrlllrlllrl case11lrlllrlllrr

theorem case11lrlllrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23244) :=
  EmptyBox.join 29 19779 case11lrlllrllll case11lrlllrlllr

theorem case11lrlllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) :=
  EmptyBox.join 2 23244 case11lrlllrlll case11lrlllrllr

theorem case11lrlllrlrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) 29 56260) :=
  EmptyBox.join 4 22595 case11lrlllrlrlrll case11lrlllrlrlrlr

theorem case11lrlllrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) 3 4969) :=
  EmptyBox.join 29 56260 case11lrlllrlrlrl case11lrlllrlrlrr

theorem case11lrlllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) 2 23265) :=
  EmptyBox.join 3 4969 case11lrlllrlrll case11lrlllrlrlr

theorem case11lrlllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) 29 33360) :=
  EmptyBox.join 2 23265 case11lrlllrlrl case11lrlllrlrr

theorem case11lrlllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) 4 26988) :=
  EmptyBox.join 29 33360 case11lrlllrll case11lrlllrlr

theorem case11lrlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 5 11023) :=
  EmptyBox.join 4 26988 case11lrlllrl case11lrlllrr

theorem case11lrlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) :=
  EmptyBox.join 5 11023 case11lrllll case11lrlllr

theorem case11lrllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) 4 26988) :=
  EmptyBox.join 5 15653 case11lrllrlrll case11lrllrlrlr

theorem case11lrllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) 5 11023) :=
  EmptyBox.join 4 26988 case11lrllrlrl case11lrllrlrr

theorem case11lrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) 28 65996) :=
  EmptyBox.join 5 11023 case11lrllrll case11lrllrlr

theorem case11lrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) 20 7750) :=
  EmptyBox.join 28 65996 case11lrllrl case11lrllrr

theorem case11lrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) 20 17745) :=
  EmptyBox.join 20 7750 case11lrlll case11lrllr

theorem case11lrl : EmptyBox (config 16 11) (setHi (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) 29 78014) :=
  EmptyBox.join 20 17745 case11lrll case11lrlr

theorem case11lr : EmptyBox (config 16 11) (setLo (setHi (seed (config 16 11)) 5 19005) 4 19005) :=
  EmptyBox.join 29 78014 case11lrl case11lrr

theorem case11l : EmptyBox (config 16 11) (setHi (seed (config 16 11)) 5 19005) :=
  EmptyBox.join 4 19005 case11ll case11lr

theorem case11rlllrllrllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) 29 28728) :=
  EmptyBox.join 5 22000 case11rlllrllrllrlrrl case11rlllrllrllrlrrr

theorem case11rlllrllrllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) 4 13893) :=
  EmptyBox.join 29 28728 case11rlllrllrllrlrl case11rlllrllrllrlrr

theorem case11rlllrllrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) 20 11649) :=
  EmptyBox.join 4 13893 case11rlllrllrllrll case11rlllrllrllrlr

theorem case11rlllrllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) 3 9725) :=
  EmptyBox.join 20 11649 case11rlllrllrllrl case11rlllrllrllrr

theorem case11rlllrllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) 5 24785) :=
  EmptyBox.join 3 9725 case11rlllrllrlll case11rlllrllrllr

theorem case11rlllrllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) 28 64960) :=
  EmptyBox.join 5 24785 case11rlllrllrll case11rlllrllrlr

theorem case11rlllrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 2 21417) :=
  EmptyBox.join 28 64960 case11rlllrllrl case11rlllrllrr

theorem case11rlllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) :=
  EmptyBox.join 2 21417 case11rlllrlll case11rlllrllr

theorem case11rlllrlrlrrrllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) 20 4004) :=
  EmptyBox.join 5 23423 case11rlllrlrlrrrllrl case11rlllrlrlrrrllrr

theorem case11rlllrlrlrrrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) 2 28299) :=
  EmptyBox.join 20 4004 case11rlllrlrlrrrlll case11rlllrlrlrrrllr

theorem case11rlllrlrlrrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) 20 11594) :=
  EmptyBox.join 2 28299 case11rlllrlrlrrrll case11rlllrlrlrrrlr

theorem case11rlllrlrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) 29 28728) :=
  EmptyBox.join 20 11594 case11rlllrlrlrrrl case11rlllrlrlrrrr

theorem case11rlllrlrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) 4 13893) :=
  EmptyBox.join 29 28728 case11rlllrlrlrrl case11rlllrlrlrrr

theorem case11rlllrlrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) 3 9398) :=
  EmptyBox.join 4 13893 case11rlllrlrlrl case11rlllrlrlrr

theorem case11rlllrlrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) 5 26622) :=
  EmptyBox.join 3 9398 case11rlllrlrll case11rlllrlrlr

theorem case11rlllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 2 25062) :=
  EmptyBox.join 5 26622 case11rlllrlrl case11rlllrlrr

theorem case11rlllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) :=
  EmptyBox.join 2 25062 case11rlllrll case11rlllrlr

theorem case11rlllrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) 29 92230) :=
  EmptyBox.join 2 24928 case11rlllrrll case11rlllrrlr

theorem case11rlllrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) 29 48790) :=
  EmptyBox.join 29 92230 case11rlllrrl case11rlllrrr

theorem case11rlllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) 4 6833) :=
  EmptyBox.join 29 48790 case11rlllrl case11rlllrr

theorem case11rlll : EmptyBox (config 16 11) (setHi (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 20 16530) :=
  EmptyBox.join 4 6833 case11rllll case11rlllr

theorem case11rll : EmptyBox (config 16 11) (setHi (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) :=
  EmptyBox.join 20 16530 case11rlll case11rllr

theorem case11rlrlrllllllrll : EmptyBox (config 16 11) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) :=
  EmptyBox.join 5 21846 case11rlrlrllllllrlll case11rlrlrllllllrllr

theorem case11rlrlrllllllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) 2 19892) :=
  EmptyBox.join 5 22774 case11rlrlrllllllrlrl case11rlrlrllllllrlrr

theorem case11rlrlrllllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) 20 11563) :=
  EmptyBox.join 2 19892 case11rlrlrllllllrll case11rlrlrllllllrlr

theorem case11rlrlrllllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 3 9282) :=
  EmptyBox.join 20 11563 case11rlrlrllllllrl case11rlrlrllllllrr

theorem case11rlrlrllllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) :=
  EmptyBox.join 3 9282 case11rlrlrlllllll case11rlrlrllllllr

theorem case11rlrlrlllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) 20 12546) :=
  EmptyBox.join 5 22929 case11rlrlrlllllrll case11rlrlrlllllrlr

theorem case11rlrlrlllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 4 23635) :=
  EmptyBox.join 20 12546 case11rlrlrlllllrl case11rlrlrlllllrr

theorem case11rlrlrlllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) :=
  EmptyBox.join 4 23635 case11rlrlrllllll case11rlrlrlllllr

theorem case11rlrlrllllrlrrl : EmptyBox (config 16 11) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) :=
  EmptyBox.join 4 23635 case11rlrlrllllrlrrll case11rlrlrllllrlrrlr

theorem case11rlrlrllllrlrrr : EmptyBox (config 16 11) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) 5 29424) :=
  EmptyBox.join 4 23635 case11rlrlrllllrlrrrl case11rlrlrllllrlrrrr

theorem case11rlrlrllllrlrr : EmptyBox (config 16 11) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) 3 10990) :=
  EmptyBox.join 5 29424 case11rlrlrllllrlrrl case11rlrlrllllrlrrr

theorem case11rlrlrllllrlr : EmptyBox (config 16 11) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) 2 20250) :=
  EmptyBox.join 3 10990 case11rlrlrllllrlrl case11rlrlrllllrlrr

theorem case11rlrlrllllrl : EmptyBox (config 16 11) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) 20 14406) :=
  EmptyBox.join 2 20250 case11rlrlrllllrll case11rlrlrllllrlr

theorem case11rlrlrllllr : EmptyBox (config 16 11) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) 5 25770) :=
  EmptyBox.join 20 14406 case11rlrlrllllrl case11rlrlrllllrr

theorem case11rlrlrllll : EmptyBox (config 16 11) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (seed (config 16 11)) 5 19005) 20 23233) 4 19005) 29 80151) 3 5717) 29 34257) 4 26988) 28 71239) 2 23265) :=
  EmptyBox.join 5 25770 case11rlrlrlllll case11rlrlrllllr
