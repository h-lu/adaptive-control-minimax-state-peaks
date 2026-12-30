module

public import PeakReview.Proofs.Atlas.R21.Tests0000
public import PeakReview.Proofs.Atlas.R21.Tests0001
public import PeakReview.Proofs.Atlas.R21.Tests0002
public import PeakReview.Proofs.Atlas.R21.Tests0003
public import PeakReview.Proofs.Atlas.R21.Tests0004
public import PeakReview.Proofs.Atlas.R21.Tests0005
public import PeakReview.Proofs.Atlas.R21.Tests0006
public import PeakReview.Proofs.Atlas.R21.Tests0007
public import PeakReview.Proofs.Atlas.R21.Tests0008

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R21

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case00lllllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 5 6393) 29 28728) :=
  EmptyBox.join 4 2428 case00lllllrrl case00lllllrrr

theorem case00lllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 5 6393) :=
  EmptyBox.join 29 28728 case00lllllrl case00lllllrr

theorem case00lllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) :=
  EmptyBox.join 5 6393 case00llllll case00lllllr

theorem case00llllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 2 23265) :=
  EmptyBox.join 4 3352 case00llllrlll case00llllrllr

theorem case00llllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) :=
  EmptyBox.join 2 23265 case00llllrll case00llllrlr

theorem case00llllrrlllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 2 23810) 20 14060) :=
  EmptyBox.join 20 6202 case00llllrrllllll case00llllrrlllllr

theorem case00llllrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 2 23810) :=
  EmptyBox.join 20 14060 case00llllrrlllll case00llllrrllllr

theorem case00llllrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) :=
  EmptyBox.join 2 23810 case00llllrrllll case00llllrrlllr

theorem case00llllrrllrllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) 2 24744) 3 25887) 2 20047) 29 26856) :=
  EmptyBox.join 3 29878 case00llllrrllrllrrrl case00llllrrllrllrrrr

theorem case00llllrrllrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) 2 24744) 3 25887) 2 20047) :=
  EmptyBox.join 29 26856 case00llllrrllrllrrl case00llllrrllrllrrr

theorem case00llllrrllrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) 2 24744) 3 25887) :=
  EmptyBox.join 2 20047 case00llllrrllrllrl case00llllrrllrllrr

theorem case00llllrrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) 2 24744) :=
  EmptyBox.join 3 25887 case00llllrrllrlll case00llllrrllrllr

theorem case00llllrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) :=
  EmptyBox.join 2 24744 case00llllrrllrll case00llllrrllrlr

theorem case00llllrrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) 29 29280) :=
  EmptyBox.join 2 23265 case00llllrrllrrl case00llllrrllrrr

theorem case00llllrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 5 15653) :=
  EmptyBox.join 29 29280 case00llllrrllrl case00llllrrllrr

theorem case00llllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) :=
  EmptyBox.join 5 15653 case00llllrrlll case00llllrrllr

theorem case00llllrrlrrlllrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) 28 58641) 2 19579) 20 14060) 3 29878) 20 6202) :=
  EmptyBox.join 2 21261 case00llllrrlrrlllrlrlrll case00llllrrlrrlllrlrlrlr

theorem case00llllrrlrrlllrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) 28 58641) 2 19579) 20 14060) 3 29878) :=
  EmptyBox.join 20 6202 case00llllrrlrrlllrlrlrl case00llllrrlrrlllrlrlrr

theorem case00llllrrlrrlllrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) 28 58641) 2 19579) 20 14060) :=
  EmptyBox.join 3 29878 case00llllrrlrrlllrlrll case00llllrrlrrlllrlrlr

theorem case00llllrrlrrlllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) 28 58641) 2 19579) :=
  EmptyBox.join 20 14060 case00llllrrlrrlllrlrl case00llllrrlrrlllrlrr

theorem case00llllrrlrrlllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) 28 58641) :=
  EmptyBox.join 2 19579 case00llllrrlrrlllrll case00llllrrlrrlllrlr

theorem case00llllrrlrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) 5 15653) :=
  EmptyBox.join 28 58641 case00llllrrlrrlllrl case00llllrrlrrlllrr

theorem case00llllrrlrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) 4 4007) :=
  EmptyBox.join 5 15653 case00llllrrlrrllll case00llllrrlrrlllr

theorem case00llllrrlrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) 29 29280) :=
  EmptyBox.join 4 4007 case00llllrrlrrlll case00llllrrlrrllr

theorem case00llllrrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) 2 23265) :=
  EmptyBox.join 29 29280 case00llllrrlrrll case00llllrrlrrlr

theorem case00llllrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) 3 25887) :=
  EmptyBox.join 2 23265 case00llllrrlrrl case00llllrrlrrr

theorem case00llllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) 4 2428) :=
  EmptyBox.join 3 25887 case00llllrrlrl case00llllrrlrr

theorem case00llllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) 29 35050) :=
  EmptyBox.join 4 2428 case00llllrrll case00llllrrlr

theorem case00llllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) 29 25101) :=
  EmptyBox.join 29 35050 case00llllrrl case00llllrrr

theorem case00llllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 5 11023) :=
  EmptyBox.join 29 25101 case00llllrl case00llllrr

theorem case00llll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) :=
  EmptyBox.join 5 11023 case00lllll case00llllr

theorem case00lllrlrlrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) 2 24823) 2 21116) 3 25887) 4 3352) 20 14060) :=
  EmptyBox.join 5 30340 case00lllrlrlrrrll case00lllrlrlrrrlr

theorem case00lllrlrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) 2 24823) 2 21116) 3 25887) 4 3352) :=
  EmptyBox.join 20 14060 case00lllrlrlrrrl case00lllrlrlrrrr

theorem case00lllrlrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) 2 24823) 2 21116) 3 25887) :=
  EmptyBox.join 4 3352 case00lllrlrlrrl case00lllrlrlrrr

theorem case00lllrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) 2 24823) 2 21116) :=
  EmptyBox.join 3 25887 case00lllrlrlrl case00lllrlrlrr

theorem case00lllrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) 2 24823) :=
  EmptyBox.join 2 21116 case00lllrlrll case00lllrlrlr

theorem case00lllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 5 26988) :=
  EmptyBox.join 2 24823 case00lllrlrl case00lllrlrr

theorem case00lllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) :=
  EmptyBox.join 5 26988 case00lllrll case00lllrlr

theorem case00lllrrlllllrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) 2 20362) 3 29878) :=
  EmptyBox.join 5 21690 case00lllrrlllllrlrrl case00lllrrlllllrlrrr

theorem case00lllrrlllllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) 2 20362) :=
  EmptyBox.join 3 29878 case00lllrrlllllrlrl case00lllrrlllllrlrr

theorem case00lllrrlllllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) :=
  EmptyBox.join 2 20362 case00lllrrlllllrll case00lllrrlllllrlr

theorem case00lllrrlllllrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) 3 29837) 20 14060) :=
  EmptyBox.join 20 8370 case00lllrrlllllrrrll case00lllrrlllllrrrlr

theorem case00lllrrlllllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) 3 29837) :=
  EmptyBox.join 20 14060 case00lllrrlllllrrrl case00lllrrlllllrrrr

theorem case00lllrrlllllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) 5 23635) :=
  EmptyBox.join 3 29837 case00lllrrlllllrrl case00lllrrlllllrrr

theorem case00lllrrlllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 3 25887) :=
  EmptyBox.join 5 23635 case00lllrrlllllrl case00lllrrlllllrr

theorem case00lllrrlllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) :=
  EmptyBox.join 3 25887 case00lllrrllllll case00lllrrlllllr

theorem case00lllrrllllrlrlrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 3 29878) 4 4718) 3 31554) :=
  EmptyBox.join 5 21690 case00lllrrllllrlrlrlrlrl case00lllrrllllrlrlrlrlrr

theorem case00lllrrllllrlrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 3 29878) 4 4718) :=
  EmptyBox.join 3 31554 case00lllrrllllrlrlrlrll case00lllrrllllrlrlrlrlr

theorem case00lllrrllllrlrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 3 29878) :=
  EmptyBox.join 4 4718 case00lllrrllllrlrlrlrl case00lllrrllllrlrlrlrr

theorem case00lllrrllllrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) :=
  EmptyBox.join 3 29878 case00lllrrllllrlrlrll case00lllrrllllrlrlrlr

theorem case00lllrrllllrlrlrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 3 29878) 4 4644) :=
  EmptyBox.join 2 21593 case00lllrrllllrlrlrrrll case00lllrrllllrlrlrrrlr

theorem case00lllrrllllrlrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 3 29878) :=
  EmptyBox.join 4 4644 case00lllrrllllrlrlrrrl case00lllrrllllrlrlrrrr

theorem case00lllrrllllrlrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) :=
  EmptyBox.join 3 29878 case00lllrrllllrlrlrrl case00lllrrllllrlrlrrr

theorem case00lllrrllllrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) :=
  EmptyBox.join 5 23635 case00lllrrllllrlrlrl case00lllrrllllrlrlrr

theorem case00lllrrllllrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) :=
  EmptyBox.join 3 25887 case00lllrrllllrlrll case00lllrrllllrlrlr

theorem case00lllrrllllrlrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) 28 58641) :=
  EmptyBox.join 3 29878 case00lllrrllllrlrrrrll case00lllrrllllrlrrrrlr

theorem case00lllrrllllrlrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) 5 23635) :=
  EmptyBox.join 28 58641 case00lllrrllllrlrrrrl case00lllrrllllrlrrrrr

theorem case00lllrrllllrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) 3 25887) :=
  EmptyBox.join 5 23635 case00lllrrllllrlrrrl case00lllrrllllrlrrrr

theorem case00lllrrllllrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) 20 8370) :=
  EmptyBox.join 3 25887 case00lllrrllllrlrrl case00lllrrllllrlrrr

theorem case00lllrrllllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) 2 20003) :=
  EmptyBox.join 20 8370 case00lllrrllllrlrl case00lllrrllllrlrr

theorem case00lllrrllllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) 20 14060) :=
  EmptyBox.join 2 20003 case00lllrrllllrll case00lllrrllllrlr

theorem case00lllrrllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 4 3352) :=
  EmptyBox.join 20 14060 case00lllrrllllrl case00lllrrllllrr

theorem case00lllrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) :=
  EmptyBox.join 4 3352 case00lllrrlllll case00lllrrllllr

theorem case00lllrrlllrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 3 25887) 5 22911) 2 27256) 4 2428) :=
  EmptyBox.join 5 25276 case00lllrrlllrrrlrl case00lllrrlllrrrlrr

theorem case00lllrrlllrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 3 25887) 5 22911) 2 27256) :=
  EmptyBox.join 4 2428 case00lllrrlllrrrll case00lllrrlllrrrlr

theorem case00lllrrlllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 3 25887) 5 22911) :=
  EmptyBox.join 2 27256 case00lllrrlllrrrl case00lllrrlllrrrr

theorem case00lllrrlllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) 3 25887) :=
  EmptyBox.join 5 22911 case00lllrrlllrrl case00lllrrlllrrr

theorem case00lllrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 2 23265) :=
  EmptyBox.join 3 25887 case00lllrrlllrl case00lllrrlllrr

theorem case00lllrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) :=
  EmptyBox.join 2 23265 case00lllrrllll case00lllrrlllr

theorem case00lllrrllrllrllrllrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 4 1858) 28 58641) 19 10916) 1 23265) :=
  EmptyBox.join 5 21690 case00lllrrllrllrllrllrllll case00lllrrllrllrllrllrlllr

theorem case00lllrrllrllrllrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 4 1858) 28 58641) 19 10916) :=
  EmptyBox.join 1 23265 case00lllrrllrllrllrllrlll case00lllrrllrllrllrllrllr

theorem case00lllrrllrllrllrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 4 1858) 28 58641) :=
  EmptyBox.join 19 10916 case00lllrrllrllrllrllrll case00lllrrllrllrllrllrlr

theorem case00lllrrllrllrllrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 4 1858) :=
  EmptyBox.join 28 58641 case00lllrrllrllrllrllrl case00lllrrllrllrllrllrr

theorem case00lllrrllrllrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) :=
  EmptyBox.join 4 1858 case00lllrrllrllrllrlll case00lllrrllrllrllrllr

theorem case00lllrrllrllrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) :=
  EmptyBox.join 20 14060 case00lllrrllrllrllrll case00lllrrllrllrllrlr

theorem case00lllrrllrllrllrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 5 21690) 4 1858) :=
  EmptyBox.join 3 31287 case00lllrrllrllrllrrllrl case00lllrrllrllrllrrllrr

theorem case00lllrrllrllrllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 5 21690) :=
  EmptyBox.join 4 1858 case00lllrrllrllrllrrlll case00lllrrllrllrllrrllr

theorem case00lllrrllrllrllrrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 5 21690) 4 1858) 19 10916) :=
  EmptyBox.join 2 22132 case00lllrrllrllrllrrlrrll case00lllrrllrllrllrrlrrlr

theorem case00lllrrllrllrllrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 5 21690) 4 1858) :=
  EmptyBox.join 19 10916 case00lllrrllrllrllrrlrrl case00lllrrllrllrllrrlrrr

theorem case00lllrrllrllrllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) 5 21690) :=
  EmptyBox.join 4 1858 case00lllrrllrllrllrrlrl case00lllrrllrllrllrrlrr

theorem case00lllrrllrllrllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) 20 14060) :=
  EmptyBox.join 5 21690 case00lllrrllrllrllrrll case00lllrrllrllrllrrlr

theorem case00lllrrllrllrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) 3 29878) :=
  EmptyBox.join 20 14060 case00lllrrllrllrllrrl case00lllrrllrllrllrrr

theorem case00lllrrllrllrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 2 20341) :=
  EmptyBox.join 3 29878 case00lllrrllrllrllrl case00lllrrllrllrllrr

theorem case00lllrrllrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) :=
  EmptyBox.join 2 20341 case00lllrrllrllrlll case00lllrrllrllrllr

theorem case00lllrrllrllrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) 4 1858) 28 58641) :=
  EmptyBox.join 28 28615 case00lllrrllrllrlrlrll case00lllrrllrllrlrlrlr

theorem case00lllrrllrllrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) 4 1858) :=
  EmptyBox.join 28 58641 case00lllrrllrllrlrlrl case00lllrrllrllrlrlrr

theorem case00lllrrllrllrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) :=
  EmptyBox.join 4 1858 case00lllrrllrllrlrll case00lllrrllrllrlrlr

theorem case00lllrrllrllrlrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) 2 20470) 20 14060) 4 1858) :=
  EmptyBox.join 5 25580 case00lllrrllrllrlrrrlrl case00lllrrllrllrlrrrlrr

theorem case00lllrrllrllrlrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) 2 20470) 20 14060) :=
  EmptyBox.join 4 1858 case00lllrrllrllrlrrrll case00lllrrllrllrlrrrlr

theorem case00lllrrllrllrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) 2 20470) :=
  EmptyBox.join 20 14060 case00lllrrllrllrlrrrl case00lllrrllrllrlrrrr

theorem case00lllrrllrllrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) 3 29426) :=
  EmptyBox.join 2 20470 case00lllrrllrllrlrrl case00lllrrllrllrlrrr

theorem case00lllrrllrllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 5 23635) :=
  EmptyBox.join 3 29426 case00lllrrllrllrlrl case00lllrrllrllrlrr

theorem case00lllrrllrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) :=
  EmptyBox.join 5 23635 case00lllrrllrllrll case00lllrrllrllrlr

theorem case00lllrrllrllrrlllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 28 58641) 4 1852) 20 14060) :=
  EmptyBox.join 5 21690 case00lllrrllrllrrllllll case00lllrrllrllrrlllllr

theorem case00lllrrllrllrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 28 58641) 4 1852) :=
  EmptyBox.join 20 14060 case00lllrrllrllrrlllll case00lllrrllrllrrllllr

theorem case00lllrrllrllrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 28 58641) :=
  EmptyBox.join 4 1852 case00lllrrllrllrrllll case00lllrrllrllrrlllr

theorem case00lllrrllrllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) :=
  EmptyBox.join 28 58641 case00lllrrllrllrrlll case00lllrrllrllrrllr

theorem case00lllrrllrllrrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 4 1695) 28 58641) :=
  EmptyBox.join 29 30452 case00lllrrllrllrrlrlll case00lllrrllrllrrlrllr

theorem case00lllrrllrllrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 4 1695) :=
  EmptyBox.join 28 58641 case00lllrrllrllrrlrll case00lllrrllrllrrlrlr

theorem case00lllrrllrllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) :=
  EmptyBox.join 4 1695 case00lllrrllrllrrlrl case00lllrrllrllrrlrr

theorem case00lllrrllrllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) :=
  EmptyBox.join 5 23635 case00lllrrllrllrrll case00lllrrllrllrrlr

theorem case00lllrrllrllrrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 20 14060) 19 10916) 2 20470) :=
  EmptyBox.join 5 21690 case00lllrrllrllrrrlllrl case00lllrrllrllrrrlllrr

theorem case00lllrrllrllrrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 20 14060) 19 10916) :=
  EmptyBox.join 2 20470 case00lllrrllrllrrrllll case00lllrrllrllrrrlllr

theorem case00lllrrllrllrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) 20 14060) :=
  EmptyBox.join 19 10916 case00lllrrllrllrrrlll case00lllrrllrllrrrllr

theorem case00lllrrllrllrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) 5 23635) :=
  EmptyBox.join 20 14060 case00lllrrllrllrrrll case00lllrrllrllrrrlr

theorem case00lllrrllrllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) 3 28777) :=
  EmptyBox.join 5 23635 case00lllrrllrllrrrl case00lllrrllrllrrrr

theorem case00lllrrllrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 29 28808) :=
  EmptyBox.join 3 28777 case00lllrrllrllrrl case00lllrrllrllrrr

theorem case00lllrrllrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) :=
  EmptyBox.join 29 28808 case00lllrrllrllrl case00lllrrllrllrr

theorem case00lllrrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) :=
  EmptyBox.join 3 25887 case00lllrrllrlll case00lllrrllrllr

theorem case00lllrrllrlrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) 2 25076) :=
  EmptyBox.join 4 1346 case00lllrrllrlrrlllll case00lllrrllrlrrllllr

theorem case00lllrrllrlrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) :=
  EmptyBox.join 2 25076 case00lllrrllrlrrllll case00lllrrllrlrrlllr

theorem case00lllrrllrlrrllrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) 2 25076) 29 29003) 4 1470) :=
  EmptyBox.join 29 27246 case00lllrrllrlrrllrllrl case00lllrrllrlrrllrllrr

theorem case00lllrrllrlrrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) 2 25076) 29 29003) :=
  EmptyBox.join 4 1470 case00lllrrllrlrrllrlll case00lllrrllrlrrllrllr

theorem case00lllrrllrlrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) 2 25076) :=
  EmptyBox.join 29 29003 case00lllrrllrlrrllrll case00lllrrllrlrrllrlr

theorem case00lllrrllrlrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 5 21690) :=
  EmptyBox.join 2 25076 case00lllrrllrlrrllrl case00lllrrllrlrrllrr

theorem case00lllrrllrlrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) :=
  EmptyBox.join 5 21690 case00lllrrllrlrrlll case00lllrrllrlrrllr

theorem case00lllrrllrlrrlrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) 29 28808) 3 29878) 5 25580) :=
  EmptyBox.join 4 1858 case00lllrrllrlrrlrllrll case00lllrrllrlrrlrllrlr

theorem case00lllrrllrlrrlrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) 29 28808) 3 29878) :=
  EmptyBox.join 5 25580 case00lllrrllrlrrlrllrl case00lllrrllrlrrlrllrr

theorem case00lllrrllrlrrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) 29 28808) :=
  EmptyBox.join 3 29878 case00lllrrllrlrrlrlll case00lllrrllrlrrlrllr

theorem case00lllrrllrlrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) 29 28808) :=
  EmptyBox.join 3 28777 case00lllrrllrlrrlrlrl case00lllrrllrlrrlrlrr

theorem case00lllrrllrlrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) :=
  EmptyBox.join 29 28808 case00lllrrllrlrrlrll case00lllrrllrlrrlrlr

theorem case00lllrrllrlrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) 2 25076) :=
  EmptyBox.join 4 1346 case00lllrrllrlrrlrrl case00lllrrllrlrrlrrr

theorem case00lllrrllrlrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) 5 23635) :=
  EmptyBox.join 2 25076 case00lllrrllrlrrlrl case00lllrrllrlrrlrr

theorem case00lllrrllrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) 2 27351) :=
  EmptyBox.join 5 23635 case00lllrrllrlrrll case00lllrrllrlrrlr

theorem case00lllrrllrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) 3 25887) :=
  EmptyBox.join 2 27351 case00lllrrllrlrrl case00lllrrllrlrrr

theorem case00lllrrllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 2 23429) :=
  EmptyBox.join 3 25887 case00lllrrllrlrl case00lllrrllrlrr

theorem case00lllrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) :=
  EmptyBox.join 2 23429 case00lllrrllrll case00lllrrllrlr

theorem case00lllrrllrrlrlrlrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) 4 4294) 28 58641) 5 21690) :=
  EmptyBox.join 3 31490 case00lllrrllrrlrlrlrllll case00lllrrllrrlrlrlrlllr

theorem case00lllrrllrrlrlrlrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) 4 4294) 28 58641) 5 21690) 20 14060) :=
  EmptyBox.join 2 21485 case00lllrrllrrlrlrlrllrll case00lllrrllrrlrlrlrllrlr

theorem case00lllrrllrrlrlrlrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) 4 4294) 28 58641) 5 21690) :=
  EmptyBox.join 20 14060 case00lllrrllrrlrlrlrllrl case00lllrrllrrlrlrlrllrr

theorem case00lllrrllrrlrlrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) 4 4294) 28 58641) :=
  EmptyBox.join 5 21690 case00lllrrllrrlrlrlrlll case00lllrrllrrlrlrlrllr

theorem case00lllrrllrrlrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) 4 4294) :=
  EmptyBox.join 28 58641 case00lllrrllrrlrlrlrll case00lllrrllrrlrlrlrlr

theorem case00lllrrllrrlrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) 2 19902) :=
  EmptyBox.join 4 4294 case00lllrrllrrlrlrlrl case00lllrrllrrlrlrlrr

theorem case00lllrrllrrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) 29 28808) :=
  EmptyBox.join 2 19902 case00lllrrllrrlrlrll case00lllrrllrrlrlrlr

theorem case00lllrrllrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 3 29878) :=
  EmptyBox.join 29 28808 case00lllrrllrrlrlrl case00lllrrllrrlrlrr

theorem case00lllrrllrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) :=
  EmptyBox.join 3 29878 case00lllrrllrrlrll case00lllrrllrrlrlr

theorem case00lllrrllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) :=
  EmptyBox.join 2 23265 case00lllrrllrrlrl case00lllrrllrrlrr

theorem case00lllrrllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) :=
  EmptyBox.join 3 25887 case00lllrrllrrll case00lllrrllrrlr

theorem case00lllrrllrrrrllrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) 3 29878) 2 20375) 28 58641) 4 4675) 20 14060) :=
  EmptyBox.join 5 25294 case00lllrrllrrrrllrrllll case00lllrrllrrrrllrrlllr

theorem case00lllrrllrrrrllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) 3 29878) 2 20375) 28 58641) 4 4675) :=
  EmptyBox.join 20 14060 case00lllrrllrrrrllrrlll case00lllrrllrrrrllrrllr

theorem case00lllrrllrrrrllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) 3 29878) 2 20375) 28 58641) :=
  EmptyBox.join 4 4675 case00lllrrllrrrrllrrll case00lllrrllrrrrllrrlr

theorem case00lllrrllrrrrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) 3 29878) 2 20375) :=
  EmptyBox.join 28 58641 case00lllrrllrrrrllrrl case00lllrrllrrrrllrrr

theorem case00lllrrllrrrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) 3 29878) :=
  EmptyBox.join 2 20375 case00lllrrllrrrrllrl case00lllrrllrrrrllrr

theorem case00lllrrllrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) :=
  EmptyBox.join 3 29878 case00lllrrllrrrrlll case00lllrrllrrrrllr

theorem case00lllrrllrrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) 29 28808) :=
  EmptyBox.join 3 29878 case00lllrrllrrrrlrl case00lllrrllrrrrlrr

theorem case00lllrrllrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) 2 23265) :=
  EmptyBox.join 29 28808 case00lllrrllrrrrll case00lllrrllrrrrlr

theorem case00lllrrllrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) 3 25887) :=
  EmptyBox.join 2 23265 case00lllrrllrrrrl case00lllrrllrrrrr

theorem case00lllrrllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) 5 23635) :=
  EmptyBox.join 3 25887 case00lllrrllrrrl case00lllrrllrrrr

theorem case00lllrrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3204) :=
  EmptyBox.join 5 23635 case00lllrrllrrl case00lllrrllrrr

theorem case00lllrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) :=
  EmptyBox.join 4 3204 case00lllrrllrl case00lllrrllrr

theorem case00lllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) :=
  EmptyBox.join 29 25973 case00lllrrlll case00lllrrllr

theorem case00lllrrlrlllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 3 29440) 20 14060) 2 20717) :=
  EmptyBox.join 20 8370 case00lllrrlrlllrrlrl case00lllrrlrlllrrlrr

theorem case00lllrrlrlllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 3 29440) 20 14060) :=
  EmptyBox.join 2 20717 case00lllrrlrlllrrll case00lllrrlrlllrrlr

theorem case00lllrrlrlllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 3 29440) :=
  EmptyBox.join 20 14060 case00lllrrlrlllrrl case00lllrrlrlllrrr

theorem case00lllrrlrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) :=
  EmptyBox.join 3 29440 case00lllrrlrlllrl case00lllrrlrlllrr

theorem case00lllrrlrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) :=
  EmptyBox.join 3 25887 case00lllrrlrllll case00lllrrlrlllr

theorem case00lllrrlrllrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 2 27598) 5 30340) :=
  EmptyBox.join 2 25427 case00lllrrlrllrrlll case00lllrrlrllrrllr

theorem case00lllrrlrllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 2 27598) 5 30340) :=
  EmptyBox.join 2 25427 case00lllrrlrllrrlrl case00lllrrlrllrrlrr

theorem case00lllrrlrllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) 2 27598) :=
  EmptyBox.join 5 30340 case00lllrrlrllrrll case00lllrrlrllrrlr

theorem case00lllrrlrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) 3 25887) :=
  EmptyBox.join 2 27598 case00lllrrlrllrrl case00lllrrlrllrrr

theorem case00lllrrlrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23855) :=
  EmptyBox.join 3 25887 case00lllrrlrllrl case00lllrrlrllrr

theorem case00lllrrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) :=
  EmptyBox.join 2 23855 case00lllrrlrlll case00lllrrlrllr

theorem case00lllrrlrlrllrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 2 20375) 20 14060) 3 25887) 3 29878) :=
  EmptyBox.join 5 30340 case00lllrrlrlrllrlrrl case00lllrrlrlrllrlrrr

theorem case00lllrrlrlrllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 2 20375) 20 14060) 3 25887) :=
  EmptyBox.join 3 29878 case00lllrrlrlrllrlrl case00lllrrlrlrllrlrr

theorem case00lllrrlrlrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 2 20375) 20 14060) :=
  EmptyBox.join 3 25887 case00lllrrlrlrllrll case00lllrrlrlrllrlr

theorem case00lllrrlrlrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 2 20375) :=
  EmptyBox.join 20 14060 case00lllrrlrlrllrl case00lllrrlrlrllrr

theorem case00lllrrlrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) :=
  EmptyBox.join 2 20375 case00lllrrlrlrlll case00lllrrlrlrllr

theorem case00lllrrlrlrlrrrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) 2 20375) 20 14060) 5 30340) 4 4595) 19 10916) :=
  EmptyBox.join 3 31098 case00lllrrlrlrlrrrrllrll case00lllrrlrlrlrrrrllrlr

theorem case00lllrrlrlrlrrrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) 2 20375) 20 14060) 5 30340) 4 4595) :=
  EmptyBox.join 19 10916 case00lllrrlrlrlrrrrllrl case00lllrrlrlrlrrrrllrr

theorem case00lllrrlrlrlrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) 2 20375) 20 14060) 5 30340) :=
  EmptyBox.join 4 4595 case00lllrrlrlrlrrrrlll case00lllrrlrlrlrrrrllr

theorem case00lllrrlrlrlrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) 2 20375) 20 14060) :=
  EmptyBox.join 5 30340 case00lllrrlrlrlrrrrll case00lllrrlrlrlrrrrlr

theorem case00lllrrlrlrlrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) 2 20375) :=
  EmptyBox.join 20 14060 case00lllrrlrlrlrrrrl case00lllrrlrlrlrrrrr

theorem case00lllrrlrlrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) 3 29878) :=
  EmptyBox.join 2 20375 case00lllrrlrlrlrrrl case00lllrrlrlrlrrrr

theorem case00lllrrlrlrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) 3 25887) :=
  EmptyBox.join 3 29878 case00lllrrlrlrlrrl case00lllrrlrlrlrrr

theorem case00lllrrlrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) 29 23139) :=
  EmptyBox.join 3 25887 case00lllrrlrlrlrl case00lllrrlrlrlrr

theorem case00lllrrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) :=
  EmptyBox.join 29 23139 case00lllrrlrlrll case00lllrrlrlrlr

theorem case00lllrrlrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) 2 23265) :=
  EmptyBox.join 5 30340 case00lllrrlrlrrl case00lllrrlrlrrr

theorem case00lllrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 4 3352) :=
  EmptyBox.join 2 23265 case00lllrrlrlrl case00lllrrlrlrr

theorem case00lllrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) :=
  EmptyBox.join 4 3352 case00lllrrlrll case00lllrrlrlr

theorem case00lllrrlrrrlllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 4 2874) 29 28808) 20 14060) :=
  EmptyBox.join 4 1667 case00lllrrlrrrllllll case00lllrrlrrrlllllr

theorem case00lllrrlrrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 4 2874) 29 28808) :=
  EmptyBox.join 20 14060 case00lllrrlrrrlllll case00lllrrlrrrllllr

theorem case00lllrrlrrrlllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 4 2874) 29 28808) 29 30452) :=
  EmptyBox.join 4 1641 case00lllrrlrrrlllrll case00lllrrlrrrlllrlr

theorem case00lllrrlrrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 4 2874) 29 28808) :=
  EmptyBox.join 29 30452 case00lllrrlrrrlllrl case00lllrrlrrrlllrr

theorem case00lllrrlrrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 4 2874) :=
  EmptyBox.join 29 28808 case00lllrrlrrrllll case00lllrrlrrrlllr

theorem case00lllrrlrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) :=
  EmptyBox.join 4 2874 case00lllrrlrrrlll case00lllrrlrrrllr

theorem case00lllrrlrrrlrllllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 20 14060) 5 30340) 2 20409) 3 30453) 4 1944) :=
  EmptyBox.join 5 28932 case00lllrrlrrrlrllllrlrl case00lllrrlrrrlrllllrlrr

theorem case00lllrrlrrrlrllllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 20 14060) 5 30340) 2 20409) 3 30453) :=
  EmptyBox.join 4 1944 case00lllrrlrrrlrllllrll case00lllrrlrrrlrllllrlr

theorem case00lllrrlrrrlrllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 20 14060) 5 30340) 2 20409) :=
  EmptyBox.join 3 30453 case00lllrrlrrrlrllllrl case00lllrrlrrrlrllllrr

theorem case00lllrrlrrrlrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 20 14060) 5 30340) :=
  EmptyBox.join 2 20409 case00lllrrlrrrlrlllll case00lllrrlrrrlrllllr

theorem case00lllrrlrrrlrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 20 14060) :=
  EmptyBox.join 5 30340 case00lllrrlrrrlrllll case00lllrrlrrrlrlllr

theorem case00lllrrlrrrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) :=
  EmptyBox.join 20 14060 case00lllrrlrrrlrlll case00lllrrlrrrlrllr

theorem case00lllrrlrrrlrlrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) 28 58641) 4 4698) :=
  EmptyBox.join 29 27164 case00lllrrlrrrlrlrllll case00lllrrlrrrlrlrlllr

theorem case00lllrrlrrrlrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) 28 58641) :=
  EmptyBox.join 4 4698 case00lllrrlrrrlrlrlll case00lllrrlrrrlrlrllr

theorem case00lllrrlrrrlrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) :=
  EmptyBox.join 28 58641 case00lllrrlrrrlrlrll case00lllrrlrrrlrlrlr

theorem case00lllrrlrrrlrlrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) 20 14060) 5 30340) 2 20409) :=
  EmptyBox.join 4 4689 case00lllrrlrrrlrlrrllrl case00lllrrlrrrlrlrrllrr

theorem case00lllrrlrrrlrlrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) 20 14060) 5 30340) :=
  EmptyBox.join 2 20409 case00lllrrlrrrlrlrrlll case00lllrrlrrrlrlrrllr

theorem case00lllrrlrrrlrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) 20 14060) :=
  EmptyBox.join 5 30340 case00lllrrlrrrlrlrrll case00lllrrlrrrlrlrrlr

theorem case00lllrrlrrrlrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) 3 30453) :=
  EmptyBox.join 20 14060 case00lllrrlrrrlrlrrl case00lllrrlrrrlrlrrr

theorem case00lllrrlrrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) 4 3352) :=
  EmptyBox.join 3 30453 case00lllrrlrrrlrlrl case00lllrrlrrrlrlrr

theorem case00lllrrlrrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) :=
  EmptyBox.join 4 3352 case00lllrrlrrrlrll case00lllrrlrrrlrlr

theorem case00lllrrlrrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) 29 28808) :=
  EmptyBox.join 4 3352 case00lllrrlrrrlrrl case00lllrrlrrrlrrr

theorem case00lllrrlrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 3 28777) :=
  EmptyBox.join 29 28808 case00lllrrlrrrlrl case00lllrrlrrrlrr

theorem case00lllrrlrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) :=
  EmptyBox.join 3 28777 case00lllrrlrrrll case00lllrrlrrrlr

theorem case00lllrrlrrrrlllllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 2 24990) 29 29373) 4 1020) :=
  EmptyBox.join 5 28932 case00lllrrlrrrrlllllllrl case00lllrrlrrrrlllllllrr

theorem case00lllrrlrrrrlllllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 2 24990) 29 29373) :=
  EmptyBox.join 4 1020 case00lllrrlrrrrllllllll case00lllrrlrrrrlllllllr

theorem case00lllrrlrrrrllllllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 2 24990) 29 29373) 4 1094) :=
  EmptyBox.join 3 27391 case00lllrrlrrrrllllllrrl case00lllrrlrrrrllllllrrr

theorem case00lllrrlrrrrllllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 2 24990) 29 29373) :=
  EmptyBox.join 4 1094 case00lllrrlrrrrllllllrl case00lllrrlrrrrllllllrr

theorem case00lllrrlrrrrllllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 2 24990) :=
  EmptyBox.join 29 29373 case00lllrrlrrrrlllllll case00lllrrlrrrrllllllr

theorem case00lllrrlrrrrlllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) :=
  EmptyBox.join 2 24990 case00lllrrlrrrrllllll case00lllrrlrrrrlllllr

theorem case00lllrrlrrrrllllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 29 29288) :=
  EmptyBox.join 2 24990 case00lllrrlrrrrllllrll case00lllrrlrrrrllllrlr

theorem case00lllrrlrrrrllllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 29 29288) :=
  EmptyBox.join 4 1020 case00lllrrlrrrrllllrrl case00lllrrlrrrrllllrrr

theorem case00lllrrlrrrrllllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) :=
  EmptyBox.join 29 29288 case00lllrrlrrrrllllrl case00lllrrlrrrrllllrr

theorem case00lllrrlrrrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) :=
  EmptyBox.join 5 30340 case00lllrrlrrrrlllll case00lllrrlrrrrllllr

theorem case00lllrrlrrrrlllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 29 28808) :=
  EmptyBox.join 2 24990 case00lllrrlrrrrlllrlll case00lllrrlrrrrlllrllr

theorem case00lllrrlrrrrlllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) 29 28808) :=
  EmptyBox.join 2 25624 case00lllrrlrrrrlllrlrl case00lllrrlrrrrlllrlrr

theorem case00lllrrlrrrrlllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) 5 30340) :=
  EmptyBox.join 29 28808 case00lllrrlrrrrlllrll case00lllrrlrrrrlllrlr

theorem case00lllrrlrrrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) 3 29469) :=
  EmptyBox.join 5 30340 case00lllrrlrrrrlllrl case00lllrrlrrrrlllrr

theorem case00lllrrlrrrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) 20 14060) :=
  EmptyBox.join 3 29469 case00lllrrlrrrrllll case00lllrrlrrrrlllr

theorem case00lllrrlrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 2 27290) :=
  EmptyBox.join 20 14060 case00lllrrlrrrrlll case00lllrrlrrrrllr

theorem case00lllrrlrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) :=
  EmptyBox.join 2 27290 case00lllrrlrrrrll case00lllrrlrrrrlr

theorem case00lllrrlrrrrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 4 3836) :=
  EmptyBox.join 2 24990 case00lllrrlrrrrrlllll case00lllrrlrrrrrllllr

theorem case00lllrrlrrrrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) :=
  EmptyBox.join 4 3836 case00lllrrlrrrrrllll case00lllrrlrrrrrlllr

theorem case00lllrrlrrrrrllrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29878) 28 58641) 4 3836) :=
  EmptyBox.join 29 30452 case00lllrrlrrrrrllrllll case00lllrrlrrrrrllrlllr

theorem case00lllrrlrrrrrllrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29878) 28 58641) :=
  EmptyBox.join 4 3836 case00lllrrlrrrrrllrlll case00lllrrlrrrrrllrllr

theorem case00lllrrlrrrrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29878) :=
  EmptyBox.join 28 58641 case00lllrrlrrrrrllrll case00lllrrlrrrrrllrlr

theorem case00lllrrlrrrrrllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29878) :=
  EmptyBox.join 4 3836 case00lllrrlrrrrrllrrl case00lllrrlrrrrrllrrr

theorem case00lllrrlrrrrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) :=
  EmptyBox.join 3 29878 case00lllrrlrrrrrllrl case00lllrrlrrrrrllrr

theorem case00lllrrlrrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) :=
  EmptyBox.join 29 28808 case00lllrrlrrrrrlll case00lllrrlrrrrrllr

theorem case00lllrrlrrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) :=
  EmptyBox.join 2 27290 case00lllrrlrrrrrll case00lllrrlrrrrrlr

theorem case00lllrrlrrrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) :=
  EmptyBox.join 2 24990 case00lllrrlrrrrrrlll case00lllrrlrrrrrrllr

theorem case00lllrrlrrrrrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29826) :=
  EmptyBox.join 4 3836 case00lllrrlrrrrrrlrll case00lllrrlrrrrrrlrlr

theorem case00lllrrlrrrrrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) 3 29826) :=
  EmptyBox.join 4 3836 case00lllrrlrrrrrrlrrl case00lllrrlrrrrrrlrrr

theorem case00lllrrlrrrrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) 29 28808) :=
  EmptyBox.join 3 29826 case00lllrrlrrrrrrlrl case00lllrrlrrrrrrlrr

theorem case00lllrrlrrrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) 2 27290) :=
  EmptyBox.join 29 28808 case00lllrrlrrrrrrll case00lllrrlrrrrrrlr

theorem case00lllrrlrrrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) 5 30340) :=
  EmptyBox.join 2 27290 case00lllrrlrrrrrrl case00lllrrlrrrrrrr

theorem case00lllrrlrrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) 4 2428) :=
  EmptyBox.join 5 30340 case00lllrrlrrrrrl case00lllrrlrrrrrr

theorem case00lllrrlrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) 2 23324) :=
  EmptyBox.join 4 2428 case00lllrrlrrrrl case00lllrrlrrrrr

theorem case00lllrrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) 3 25887) :=
  EmptyBox.join 2 23324 case00lllrrlrrrl case00lllrrlrrrr

theorem case00lllrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) 29 25973) :=
  EmptyBox.join 3 25887 case00lllrrlrrl case00lllrrlrrr

theorem case00lllrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 5 26988) :=
  EmptyBox.join 29 25973 case00lllrrlrl case00lllrrlrr

theorem case00lllrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) :=
  EmptyBox.join 5 26988 case00lllrrll case00lllrrlr

theorem case00lllrrrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 23867) :=
  EmptyBox.join 5 23635 case00lllrrrrllrl case00lllrrrrllrr

theorem case00lllrrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) :=
  EmptyBox.join 2 23867 case00lllrrrrlll case00lllrrrrllr

theorem case00lllrrrrlrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 3352) :=
  EmptyBox.join 29 35557 case00lllrrrrlrlll case00lllrrrrlrllr

theorem case00lllrrrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) :=
  EmptyBox.join 4 3352 case00lllrrrrlrll case00lllrrrrlrlr

theorem case00lllrrrrlrrllll : EmptyBox (config 21 0) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) 2 28076) 3 28777) 29 35557) :=
  EmptyBox.join 5 30340 case00lllrrrrlrrlllll case00lllrrrrlrrllllr

theorem case00lllrrrrlrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) 2 28076) 3 28777) :=
  EmptyBox.join 29 35557 case00lllrrrrlrrllll case00lllrrrrlrrlllr

theorem case00lllrrrrlrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) 2 28076) :=
  EmptyBox.join 3 28777 case00lllrrrrlrrlll case00lllrrrrlrrllr

theorem case00lllrrrrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) :=
  EmptyBox.join 2 28076 case00lllrrrrlrrll case00lllrrrrlrrlr

theorem case00lllrrrrlrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) 3 29151) :=
  EmptyBox.join 29 35557 case00lllrrrrlrrrll case00lllrrrrlrrrlr

theorem case00lllrrrrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) 4 2428) :=
  EmptyBox.join 3 29151 case00lllrrrrlrrrl case00lllrrrrlrrrr

theorem case00lllrrrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) 2 24678) :=
  EmptyBox.join 4 2428 case00lllrrrrlrrl case00lllrrrrlrrr

theorem case00lllrrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) :=
  EmptyBox.join 2 24678 case00lllrrrrlrl case00lllrrrrlrr

theorem case00lllrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) :=
  EmptyBox.join 5 26988 case00lllrrrrll case00lllrrrrlr

theorem case00lllrrrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) 5 26988) :=
  EmptyBox.join 2 25536 case00lllrrrrrrl case00lllrrrrrrr

theorem case00lllrrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) 29 39471) :=
  EmptyBox.join 5 26988 case00lllrrrrrl case00lllrrrrrr

theorem case00lllrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) 3 25887) :=
  EmptyBox.join 29 39471 case00lllrrrrl case00lllrrrrr

theorem case00lllrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) 29 32722) :=
  EmptyBox.join 3 25887 case00lllrrrl case00lllrrrr

theorem case00lllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) 29 21086) :=
  EmptyBox.join 29 32722 case00lllrrl case00lllrrr

theorem case00lllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 5 19005) :=
  EmptyBox.join 29 21086 case00lllrl case00lllrr

theorem case00lll : EmptyBox (config 21 0) (setHi (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 5 19005 case00llll case00lllr

theorem case00llrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 4 9133) :=
  EmptyBox.join 2 23265 case00llrlrll case00llrlrlr

theorem case00llrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) :=
  EmptyBox.join 4 9133 case00llrlrl case00llrlrr

theorem case00llrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) :=
  EmptyBox.join 5 19005 case00llrll case00llrlr

theorem case00llrrrllrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 3 25887) 2 23265) 5 26988) 4 9133) 29 23139) :=
  EmptyBox.join 5 30340 case00llrrrllrlrlrl case00llrrrllrlrlrr

theorem case00llrrrllrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 3 25887) 2 23265) 5 26988) 4 9133) :=
  EmptyBox.join 29 23139 case00llrrrllrlrll case00llrrrllrlrlr

theorem case00llrrrllrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 3 25887) 2 23265) 5 26988) :=
  EmptyBox.join 4 9133 case00llrrrllrlrl case00llrrrllrlrr

theorem case00llrrrllrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 3 25887) 2 23265) :=
  EmptyBox.join 5 26988 case00llrrrllrll case00llrrrllrlr

theorem case00llrrrllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 3 25887) :=
  EmptyBox.join 2 23265 case00llrrrllrl case00llrrrllrr

theorem case00llrrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) :=
  EmptyBox.join 3 25887 case00llrrrlll case00llrrrllr

theorem case00llrrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 3 25887) :=
  EmptyBox.join 2 23265 case00llrrrlrlrl case00llrrrlrlrr

theorem case00llrrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) :=
  EmptyBox.join 3 25887 case00llrrrlrll case00llrrrlrlr

theorem case00llrrrlrrlllrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) 29 28808) 3 25887) 3 29878) :=
  EmptyBox.join 4 7673 case00llrrrlrrlllrrl case00llrrrlrrlllrrr

theorem case00llrrrlrrlllr : EmptyBox (config 21 0) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) 29 28808) 3 25887) :=
  EmptyBox.join 3 29878 case00llrrrlrrlllrl case00llrrrlrrlllrr

theorem case00llrrrlrrlll : EmptyBox (config 21 0) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) 29 28808) :=
  EmptyBox.join 3 25887 case00llrrrlrrllll case00llrrrlrrlllr

theorem case00llrrrlrrll : EmptyBox (config 21 0) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) :=
  EmptyBox.join 29 28808 case00llrrrlrrlll case00llrrrlrrllr

theorem case00llrrrlrrlrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) 29 28808) 3 25887) :=
  EmptyBox.join 4 7188 case00llrrrlrrlrrrl case00llrrrlrrlrrrr

theorem case00llrrrlrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) 29 28808) :=
  EmptyBox.join 3 25887 case00llrrrlrrlrrl case00llrrrlrrlrrr

theorem case00llrrrlrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) 2 23265) :=
  EmptyBox.join 29 28808 case00llrrrlrrlrl case00llrrrlrrlrr

theorem case00llrrrlrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) 4 9133) :=
  EmptyBox.join 2 23265 case00llrrrlrrll case00llrrrlrrlr

theorem case00llrrrlrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) 5 26988) :=
  EmptyBox.join 4 9133 case00llrrrlrrl case00llrrrlrrr

theorem case00llrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 29 25973) :=
  EmptyBox.join 5 26988 case00llrrrlrl case00llrrrlrr

theorem case00llrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) :=
  EmptyBox.join 29 25973 case00llrrrll case00llrrrlr

theorem case00llrrrrrlrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 3 25887) 29 39471) 5 26988) 4 9133) 2 23414) :=
  EmptyBox.join 29 35557 case00llrrrrrlrlrl case00llrrrrrlrlrr

theorem case00llrrrrrlrl : EmptyBox (config 21 0) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 3 25887) 29 39471) 5 26988) 4 9133) :=
  EmptyBox.join 2 23414 case00llrrrrrlrll case00llrrrrrlrlr

theorem case00llrrrrrlr : EmptyBox (config 21 0) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 3 25887) 29 39471) 5 26988) :=
  EmptyBox.join 4 9133 case00llrrrrrlrl case00llrrrrrlrr

theorem case00llrrrrrl : EmptyBox (config 21 0) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 3 25887) 29 39471) :=
  EmptyBox.join 5 26988 case00llrrrrrll case00llrrrrrlr

theorem case00llrrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) 3 25887) :=
  EmptyBox.join 29 39471 case00llrrrrrl case00llrrrrrr

theorem case00llrrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) 29 32722) :=
  EmptyBox.join 3 25887 case00llrrrrl case00llrrrrr

theorem case00llrrr : EmptyBox (config 21 0) (setLo (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) 5 19005) :=
  EmptyBox.join 29 32722 case00llrrrl case00llrrrr

theorem case00llrr : EmptyBox (config 21 0) (setLo (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) 29 21086) :=
  EmptyBox.join 5 19005 case00llrrl case00llrrr

theorem case00llr : EmptyBox (config 21 0) (setLo (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 29 21086 case00llrl case00llrr

theorem case00ll : EmptyBox (config 21 0) (setHi (setHi (seed (config 21 0)) 4 13763) 29 48790) :=
  EmptyBox.join 4 5780 case00lll case00llr

theorem case00lrl : EmptyBox (config 21 0) (setHi (setLo (setHi (seed (config 21 0)) 4 13763) 29 48790) 29 76494) :=
  EmptyBox.join 5 19005 case00lrll case00lrlr

theorem case00lr : EmptyBox (config 21 0) (setLo (setHi (seed (config 21 0)) 4 13763) 29 48790) :=
  EmptyBox.join 29 76494 case00lrl case00lrr

theorem case00l : EmptyBox (config 21 0) (setHi (seed (config 21 0)) 4 13763) :=
  EmptyBox.join 29 48790 case00ll case00lr

theorem case00 : EmptyBox (config 21 0) (seed (config 21 0)) :=
  EmptyBox.join 4 13763 case00l case00r

theorem done00 : rejects (config 21 0) := EmptyBox.done case00

theorem case02 : EmptyBox (config 21 2) (seed (config 21 2)) :=
  EmptyBox.join 5 19005 case02l case02r

theorem done02 : rejects (config 21 2) := EmptyBox.done case02

theorem case10ll : EmptyBox (config 21 10) (setHi (setHi (seed (config 21 10)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case10lll case10llr

theorem case10l : EmptyBox (config 21 10) (setHi (seed (config 21 10)) 4 19005) :=
  EmptyBox.join 5 13763 case10ll case10lr

theorem case10 : EmptyBox (config 21 10) (seed (config 21 10)) :=
  EmptyBox.join 4 19005 case10l case10r

theorem done10 : rejects (config 21 10) := EmptyBox.done case10

theorem done16 : rejects (config 21 16) := EmptyBox.done case16

theorem done18 : rejects (config 21 18) := EmptyBox.done case18

theorem case26llll : EmptyBox (config 21 26) (setHi (setHi (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 3 6881) :=
  EmptyBox.join 28 58641 case26lllll case26llllr

theorem case26lll : EmptyBox (config 21 26) (setHi (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 3 6881 case26llll case26lllr

theorem case26llrll : EmptyBox (config 21 26) (setHi (setHi (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) 5 5780) :=
  EmptyBox.join 4 15653 case26llrlll case26llrllr

theorem case26llrl : EmptyBox (config 21 26) (setHi (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) 29 48790) :=
  EmptyBox.join 5 5780 case26llrll case26llrlr

theorem case26llr : EmptyBox (config 21 26) (setLo (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 29 48790 case26llrl case26llrr

theorem case26ll : EmptyBox (config 21 26) (setHi (setHi (seed (config 21 26)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case26lll case26llr

theorem case26l : EmptyBox (config 21 26) (setHi (seed (config 21 26)) 4 19005) :=
  EmptyBox.join 5 13763 case26ll case26lr

theorem case26 : EmptyBox (config 21 26) (seed (config 21 26)) :=
  EmptyBox.join 4 19005 case26l case26r

theorem done26 : rejects (config 21 26) := EmptyBox.done case26

theorem case32lllllrllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) 29 37154) :=
  EmptyBox.join 29 32267 case32lllllrllrll case32lllllrllrlr

theorem case32lllllrllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) 29 28728) :=
  EmptyBox.join 29 37154 case32lllllrllrl case32lllllrllrr

theorem case32lllllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) 2 23265) :=
  EmptyBox.join 29 28728 case32lllllrlll case32lllllrllr

theorem case32lllllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) 4 2428) :=
  EmptyBox.join 2 23265 case32lllllrll case32lllllrlr

theorem case32lllllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 5 6393) :=
  EmptyBox.join 4 2428 case32lllllrl case32lllllrr

theorem case32lllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) :=
  EmptyBox.join 5 6393 case32llllll case32lllllr

theorem case32llll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) :=
  EmptyBox.join 4 5780 case32lllll case32llllr

theorem case32lllrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 2 23265) :=
  EmptyBox.join 4 3352 case32lllrllll case32lllrlllr

theorem case32lllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) :=
  EmptyBox.join 2 23265 case32lllrlll case32lllrllr

theorem case32lllrlrllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 2 23265) :=
  EmptyBox.join 29 29990 case32lllrlrlllll case32lllrlrllllr

theorem case32lllrlrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) :=
  EmptyBox.join 2 23265 case32lllrlrllll case32lllrlrlllr

theorem case32lllrlrllrllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) 29 29990) :=
  EmptyBox.join 3 29878 case32lllrlrllrllrll case32lllrlrllrllrlr

theorem case32lllrlrllrllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) 3 25887) :=
  EmptyBox.join 29 29990 case32lllrlrllrllrl case32lllrlrllrllrr

theorem case32lllrlrllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) 2 23265) :=
  EmptyBox.join 3 25887 case32lllrlrllrlll case32lllrlrllrllr

theorem case32lllrlrllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) 20 14060) :=
  EmptyBox.join 2 23265 case32lllrlrllrll case32lllrlrllrlr

theorem case32lllrlrllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 5 15653) :=
  EmptyBox.join 20 14060 case32lllrlrllrl case32lllrlrllrr

theorem case32lllrlrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) :=
  EmptyBox.join 5 15653 case32lllrlrlll case32lllrlrllr

theorem case32lllrlrlrllrlrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) 3 25887) 29 29990) 2 19434) 5 15653) :=
  EmptyBox.join 4 3875 case32lllrlrlrllrlrrl case32lllrlrlrllrlrrr

theorem case32lllrlrlrllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) 3 25887) 29 29990) 2 19434) :=
  EmptyBox.join 5 15653 case32lllrlrlrllrlrl case32lllrlrlrllrlrr

theorem case32lllrlrlrllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) 3 25887) 29 29990) :=
  EmptyBox.join 2 19434 case32lllrlrlrllrll case32lllrlrlrllrlr

theorem case32lllrlrlrllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) 3 25887) :=
  EmptyBox.join 29 29990 case32lllrlrlrllrl case32lllrlrlrllrr

theorem case32lllrlrlrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) 2 23265) :=
  EmptyBox.join 3 25887 case32lllrlrlrlll case32lllrlrlrllr

theorem case32lllrlrlrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) 28 58641) :=
  EmptyBox.join 2 23265 case32lllrlrlrll case32lllrlrlrlr

theorem case32lllrlrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) 4 2496) :=
  EmptyBox.join 28 58641 case32lllrlrlrl case32lllrlrlrr

theorem case32lllrlrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) 29 35550) :=
  EmptyBox.join 4 2496 case32lllrlrll case32lllrlrlr

theorem case32lllrlr : EmptyBox (config 21 32) (setLo (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) 29 25963) :=
  EmptyBox.join 29 35550 case32lllrlrl case32lllrlrr

theorem case32lllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) 4 5780) :=
  EmptyBox.join 29 25963 case32lllrll case32lllrlr

theorem case32lllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 5 11023) :=
  EmptyBox.join 4 5780 case32lllrl case32lllrr

theorem case32lll : EmptyBox (config 21 32) (setHi (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) 29 48790) :=
  EmptyBox.join 5 11023 case32llll case32lllr

theorem case32ll : EmptyBox (config 21 32) (setHi (setHi (seed (config 21 32)) 5 19005) 4 13763) :=
  EmptyBox.join 29 48790 case32lll case32llr

theorem case32l : EmptyBox (config 21 32) (setHi (seed (config 21 32)) 5 19005) :=
  EmptyBox.join 4 13763 case32ll case32lr

theorem case32rllllrllllrr : EmptyBox (config 21 32) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) 4 2903) 2 23606) 20 14060) 3 25887) 29 28465) :=
  EmptyBox.join 3 28777 case32rllllrllllrrl case32rllllrllllrrr

theorem case32rllllrllllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) 4 2903) 2 23606) 20 14060) 3 25887) :=
  EmptyBox.join 29 28465 case32rllllrllllrl case32rllllrllllrr

theorem case32rllllrllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) 4 2903) 2 23606) 20 14060) :=
  EmptyBox.join 3 25887 case32rllllrlllll case32rllllrllllr

theorem case32rllllrlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) 4 2903) 2 23606) :=
  EmptyBox.join 20 14060 case32rllllrllll case32rllllrlllr

theorem case32rllllrll : EmptyBox (config 21 32) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) 4 2903) :=
  EmptyBox.join 2 23606 case32rllllrlll case32rllllrllr

theorem case32rllllrl : EmptyBox (config 21 32) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) 29 34317) :=
  EmptyBox.join 4 2903 case32rllllrll case32rllllrlr

theorem case32rllllr : EmptyBox (config 21 32) (setLo (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) 29 23836) :=
  EmptyBox.join 29 34317 case32rllllrl case32rllllrr

theorem case32rllll : EmptyBox (config 21 32) (setHi (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) 5 26550) :=
  EmptyBox.join 29 23836 case32rlllll case32rllllr

theorem case32rlll : EmptyBox (config 21 32) (setHi (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) 4 5780) :=
  EmptyBox.join 5 26550 case32rllll case32rlllr

theorem case32rll : EmptyBox (config 21 32) (setHi (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) 29 48790) :=
  EmptyBox.join 4 5780 case32rlll case32rllr

theorem case32rl : EmptyBox (config 21 32) (setHi (setLo (seed (config 21 32)) 5 19005) 4 13763) :=
  EmptyBox.join 29 48790 case32rll case32rlr

theorem case32r : EmptyBox (config 21 32) (setLo (seed (config 21 32)) 5 19005) :=
  EmptyBox.join 4 13763 case32rl case32rr

theorem case32 : EmptyBox (config 21 32) (seed (config 21 32)) :=
  EmptyBox.join 5 19005 case32l case32r

theorem done32 : rejects (config 21 32) := EmptyBox.done case32

theorem done40 : rejects (config 21 40) := EmptyBox.done case40

theorem done42 : rejects (config 21 42) := EmptyBox.done case42

theorem done48 : rejects (config 21 48) := EmptyBox.done case48

theorem done56 : rejects (config 21 56) := EmptyBox.done case56

theorem case58llllll : EmptyBox (config 21 58) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 21 58)) 4 19005) 5 13763) 4 11023) 3 6881) 29 48790) 5 5780) :=
  EmptyBox.join 4 6393 case58lllllll case58llllllr

theorem case58lllll : EmptyBox (config 21 58) (setHi (setHi (setHi (setHi (setHi (seed (config 21 58)) 4 19005) 5 13763) 4 11023) 3 6881) 29 48790) :=
  EmptyBox.join 5 5780 case58llllll case58lllllr

theorem case58llll : EmptyBox (config 21 58) (setHi (setHi (setHi (setHi (seed (config 21 58)) 4 19005) 5 13763) 4 11023) 3 6881) :=
  EmptyBox.join 29 48790 case58lllll case58llllr

theorem case58lll : EmptyBox (config 21 58) (setHi (setHi (setHi (seed (config 21 58)) 4 19005) 5 13763) 4 11023) :=
  EmptyBox.join 3 6881 case58llll case58lllr

theorem case58ll : EmptyBox (config 21 58) (setHi (setHi (seed (config 21 58)) 4 19005) 5 13763) :=
  EmptyBox.join 4 11023 case58lll case58llr

theorem case58l : EmptyBox (config 21 58) (setHi (seed (config 21 58)) 4 19005) :=
  EmptyBox.join 5 13763 case58ll case58lr

theorem case58rll : EmptyBox (config 21 58) (setHi (setHi (setLo (seed (config 21 58)) 4 19005) 5 13763) 20 14060) :=
  EmptyBox.join 20 6202 case58rlll case58rllr

theorem case58rl : EmptyBox (config 21 58) (setHi (setLo (seed (config 21 58)) 4 19005) 5 13763) :=
  EmptyBox.join 20 14060 case58rll case58rlr

theorem case58r : EmptyBox (config 21 58) (setLo (seed (config 21 58)) 4 19005) :=
  EmptyBox.join 5 13763 case58rl case58rr

theorem case58 : EmptyBox (config 21 58) (seed (config 21 58)) :=
  EmptyBox.join 4 19005 case58l case58r

theorem done58 : rejects (config 21 58) := EmptyBox.done case58

theorem checked (j : Fin 64) (h : allowed (config 21 j.val)) : rejects (config 21 j.val) := by
  fin_cases j
  · exact done00
  · contradiction
  · exact done02
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done10
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done16
  · contradiction
  · exact done18
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done26
  · contradiction
  · contradiction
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
  · exact done42
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done48
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact done56
  · contradiction
  · exact done58
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
