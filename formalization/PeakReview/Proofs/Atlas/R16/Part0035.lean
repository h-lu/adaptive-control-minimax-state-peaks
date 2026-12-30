module

public import PeakReview.Proofs.Atlas.R16.Part0023
public import PeakReview.Proofs.Atlas.R16.Tests0024
public import PeakReview.Proofs.Atlas.R16.Tests0025
public import PeakReview.Proofs.Atlas.R16.Tests0026
public import PeakReview.Proofs.Atlas.R16.Tests0027
public import PeakReview.Proofs.Atlas.R16.Tests0028
public import PeakReview.Proofs.Atlas.R16.Tests0029
public import PeakReview.Proofs.Atlas.R16.Tests0030
public import PeakReview.Proofs.Atlas.R16.Tests0031
public import PeakReview.Proofs.Atlas.R16.Tests0032
public import PeakReview.Proofs.Atlas.R16.Tests0033
public import PeakReview.Proofs.Atlas.R16.Tests0034
public import PeakReview.Proofs.Atlas.R16.Tests0035

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R16

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case22lllllllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 4 6393) 29 81212) 20 5685) 5 6393) :=
  EmptyBox.join 29 47533 case22lllllllrllrl case22lllllllrllrr

theorem case22lllllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 4 6393) 29 81212) 20 5685) :=
  EmptyBox.join 5 6393 case22lllllllrlll case22lllllllrllr

theorem case22lllllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 4 6393) 29 81212) :=
  EmptyBox.join 20 5685 case22lllllllrll case22lllllllrlr

theorem case22lllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 4 6393) :=
  EmptyBox.join 29 81212 case22lllllllrl case22lllllllrr

theorem case22lllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) :=
  EmptyBox.join 4 6393 case22llllllll case22lllllllr

theorem case22llllllrlrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) 4 5979) 20 5409) 3 20163) 2 12393) 5 3386) :=
  EmptyBox.join 4 8097 case22llllllrlrlllrl case22llllllrlrlllrr

theorem case22llllllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) 4 5979) 20 5409) 3 20163) 2 12393) :=
  EmptyBox.join 5 3386 case22llllllrlrllll case22llllllrlrlllr

theorem case22llllllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) 4 5979) 20 5409) 3 20163) :=
  EmptyBox.join 2 12393 case22llllllrlrlll case22llllllrlrllr

theorem case22llllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) 4 5979) 20 5409) :=
  EmptyBox.join 3 20163 case22llllllrlrll case22llllllrlrlr

theorem case22llllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) 4 5979) :=
  EmptyBox.join 20 5409 case22llllllrlrl case22llllllrlrr

theorem case22llllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) 29 78022) :=
  EmptyBox.join 4 5979 case22llllllrll case22llllllrlr

theorem case22llllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 2 9503) :=
  EmptyBox.join 29 78022 case22llllllrl case22llllllrr

theorem case22llllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) :=
  EmptyBox.join 2 9503 case22lllllll case22llllllr

theorem case22lllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 29 74261) 2 9503) 20 3953) :=
  EmptyBox.join 29 36482 case22lllllrlrll case22lllllrlrlr

theorem case22lllllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 29 74261) 2 9503) 20 3953) :=
  EmptyBox.join 2 13494 case22lllllrlrrl case22lllllrlrrr

theorem case22lllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 29 74261) 2 9503) :=
  EmptyBox.join 20 3953 case22lllllrlrl case22lllllrlrr

theorem case22lllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) 29 74261) :=
  EmptyBox.join 2 9503 case22lllllrll case22lllllrlr

theorem case22lllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) 5 11023) :=
  EmptyBox.join 29 74261 case22lllllrl case22lllllrr

theorem case22lllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) 20 8705) :=
  EmptyBox.join 5 11023 case22llllll case22lllllr

theorem case22llll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 23265) :=
  EmptyBox.join 20 8705 case22lllll case22llllr

theorem case22lll : EmptyBox (config 16 22) (setHi (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) :=
  EmptyBox.join 3 23265 case22llll case22lllr

theorem case22llrllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 5648) 5 13395) 3 23076) 4 14970) :=
  EmptyBox.join 2 5277 case22llrllllrllll case22llrllllrlllr

theorem case22llrllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 5648) 5 13395) 3 23076) :=
  EmptyBox.join 4 14970 case22llrllllrlll case22llrllllrllr

theorem case22llrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 5648) 5 13395) :=
  EmptyBox.join 3 23076 case22llrllllrll case22llrllllrlr

theorem case22llrllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 5648) 5 13395) :=
  EmptyBox.join 20 10751 case22llrllllrrl case22llrllllrrr

theorem case22llrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 5648) :=
  EmptyBox.join 5 13395 case22llrllllrl case22llrllllrr

theorem case22llrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) :=
  EmptyBox.join 5 5648 case22llrlllll case22llrllllr

theorem case22llrlllrrlllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) 5 10435) 19 9106) 2 10639) :=
  EmptyBox.join 3 19247 case22llrlllrrlllllrlrl case22llrlllrrlllllrlrr

theorem case22llrlllrrlllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) 5 10435) 19 9106) :=
  EmptyBox.join 2 10639 case22llrlllrrlllllrll case22llrlllrrlllllrlr

theorem case22llrlllrrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) 5 10435) :=
  EmptyBox.join 19 9106 case22llrlllrrlllllrl case22llrlllrrlllllrr

theorem case22llrlllrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) :=
  EmptyBox.join 5 10435 case22llrlllrrllllll case22llrlllrrlllllr

theorem case22llrlllrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) :=
  EmptyBox.join 1 23469 case22llrlllrrllllrl case22llrlllrrllllrr

theorem case22llrlllrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) :=
  EmptyBox.join 2 12159 case22llrlllrrlllll case22llrlllrrllllr

theorem case22llrlllrrlllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) 19 8508) :=
  EmptyBox.join 4 16320 case22llrlllrrlllrlll case22llrlllrrlllrllr

theorem case22llrlllrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) 2 12159) :=
  EmptyBox.join 19 8508 case22llrlllrrlllrll case22llrlllrrlllrlr

theorem case22llrlllrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) 4 14375) :=
  EmptyBox.join 2 12159 case22llrlllrrlllrl case22llrlllrrlllrr

theorem case22llrlllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) 20 7925) :=
  EmptyBox.join 4 14375 case22llrlllrrllll case22llrlllrrlllr

theorem case22llrlllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 3 23201) :=
  EmptyBox.join 20 7925 case22llrlllrrlll case22llrlllrrllr

theorem case22llrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) :=
  EmptyBox.join 3 23201 case22llrlllrrll case22llrlllrrlr

theorem case22llrlllrrrllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) 29 28728) 20 4196) :=
  EmptyBox.join 2 11400 case22llrlllrrrllllrrl case22llrlllrrrllllrrr

theorem case22llrlllrrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) 29 28728) :=
  EmptyBox.join 20 4196 case22llrlllrrrllllrl case22llrlllrrrllllrr

theorem case22llrlllrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) :=
  EmptyBox.join 29 28728 case22llrlllrrrlllll case22llrlllrrrllllr

theorem case22llrlllrrrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) 29 28728) 29 37154) :=
  EmptyBox.join 5 16004 case22llrlllrrrlllrrll case22llrlllrrrlllrrlr

theorem case22llrlllrrrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) 29 28728) :=
  EmptyBox.join 29 37154 case22llrlllrrrlllrrl case22llrlllrrrlllrrr

theorem case22llrlllrrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) 2 13185) :=
  EmptyBox.join 29 28728 case22llrlllrrrlllrl case22llrlllrrrlllrr

theorem case22llrlllrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) :=
  EmptyBox.join 2 13185 case22llrlllrrrllll case22llrlllrrrlllr

theorem case22llrlllrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) 3 21038) :=
  EmptyBox.join 2 13324 case22llrlllrrrllrl case22llrlllrrrllrr

theorem case22llrlllrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 20 9284) :=
  EmptyBox.join 3 21038 case22llrlllrrrlll case22llrlllrrrllr

theorem case22llrlllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) :=
  EmptyBox.join 20 9284 case22llrlllrrrll case22llrlllrrrlr

theorem case22llrlllrrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) :=
  EmptyBox.join 20 4422 case22llrlllrrrrlllll case22llrlllrrrrllllr

theorem case22llrlllrrrrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) 29 28728) 4 16511) :=
  EmptyBox.join 29 37815 case22llrlllrrrrlllrrll case22llrlllrrrrlllrrlr

theorem case22llrlllrrrrlllrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) 29 28728) 4 16511) 5 16684) 20 7053) :=
  EmptyBox.join 2 10519 case22llrlllrrrrlllrrrlll case22llrlllrrrrlllrrrllr

theorem case22llrlllrrrrlllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) 29 28728) 4 16511) 5 16684) :=
  EmptyBox.join 20 7053 case22llrlllrrrrlllrrrll case22llrlllrrrrlllrrrlr

theorem case22llrlllrrrrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) 29 28728) 4 16511) :=
  EmptyBox.join 5 16684 case22llrlllrrrrlllrrrl case22llrlllrrrrlllrrrr

theorem case22llrlllrrrrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) 29 28728) :=
  EmptyBox.join 4 16511 case22llrlllrrrrlllrrl case22llrlllrrrrlllrrr

theorem case22llrlllrrrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) 1 23265) :=
  EmptyBox.join 29 28728 case22llrlllrrrrlllrl case22llrlllrrrrlllrr

theorem case22llrlllrrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) 3 20433) :=
  EmptyBox.join 1 23265 case22llrlllrrrrllll case22llrlllrrrrlllr

theorem case22llrlllrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9822) :=
  EmptyBox.join 3 20433 case22llrlllrrrrlll case22llrlllrrrrllr

theorem case22llrlllrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) :=
  EmptyBox.join 20 9822 case22llrlllrrrrll case22llrlllrrrrlr

theorem case22llrlllrrrrrlllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 19 11107) 20 4320) 19 6435) 2 14130) 29 28728) :=
  EmptyBox.join 5 16727 case22llrlllrrrrrlllllllrl case22llrlllrrrrrlllllllrr

theorem case22llrlllrrrrrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 19 11107) 20 4320) 19 6435) 2 14130) :=
  EmptyBox.join 29 28728 case22llrlllrrrrrllllllll case22llrlllrrrrrlllllllr

theorem case22llrlllrrrrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 19 11107) 20 4320) 19 6435) :=
  EmptyBox.join 2 14130 case22llrlllrrrrrlllllll case22llrlllrrrrrllllllr

theorem case22llrlllrrrrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 19 11107) 20 4320) :=
  EmptyBox.join 19 6435 case22llrlllrrrrrllllll case22llrlllrrrrrlllllr

theorem case22llrlllrrrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 19 11107) :=
  EmptyBox.join 20 4320 case22llrlllrrrrrlllll case22llrlllrrrrrllllr

theorem case22llrlllrrrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) :=
  EmptyBox.join 19 11107 case22llrlllrrrrrllll case22llrlllrrrrrlllr

theorem case22llrlllrrrrrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 5 16590) :=
  EmptyBox.join 2 13934 case22llrlllrrrrrllrlrl case22llrlllrrrrrllrlrr

theorem case22llrlllrrrrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) :=
  EmptyBox.join 5 16590 case22llrlllrrrrrllrll case22llrlllrrrrrllrlr

theorem case22llrlllrrrrrllrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 29 38795) 2 13934) 19 7960) 1 25887) 3 18732) :=
  EmptyBox.join 5 16727 case22llrlllrrrrrllrrllllll case22llrlllrrrrrllrrlllllr

theorem case22llrlllrrrrrllrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 29 38795) 2 13934) 19 7960) 1 25887) :=
  EmptyBox.join 3 18732 case22llrlllrrrrrllrrlllll case22llrlllrrrrrllrrllllr

theorem case22llrlllrrrrrllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 29 38795) 2 13934) 19 7960) :=
  EmptyBox.join 1 25887 case22llrlllrrrrrllrrllll case22llrlllrrrrrllrrlllr

theorem case22llrlllrrrrrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 29 38795) 2 13934) :=
  EmptyBox.join 19 7960 case22llrlllrrrrrllrrlll case22llrlllrrrrrllrrllr

theorem case22llrlllrrrrrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) 29 38795) :=
  EmptyBox.join 2 13934 case22llrlllrrrrrllrrll case22llrlllrrrrrllrrlr

theorem case22llrlllrrrrrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) 29 28728) :=
  EmptyBox.join 29 38795 case22llrlllrrrrrllrrl case22llrlllrrrrrllrrr

theorem case22llrlllrrrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) 4 16511) :=
  EmptyBox.join 29 28728 case22llrlllrrrrrllrl case22llrlllrrrrrllrr

theorem case22llrlllrrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) 3 20433) :=
  EmptyBox.join 4 16511 case22llrlllrrrrrlll case22llrlllrrrrrllr

theorem case22llrlllrrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) 20 9579) :=
  EmptyBox.join 3 20433 case22llrlllrrrrrll case22llrlllrrrrrlr

theorem case22llrlllrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) 2 12159) :=
  EmptyBox.join 20 9579 case22llrlllrrrrrl case22llrlllrrrrrr

theorem case22llrlllrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) 4 14705) :=
  EmptyBox.join 2 12159 case22llrlllrrrrl case22llrlllrrrrr

theorem case22llrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) 5 13581) :=
  EmptyBox.join 4 14705 case22llrlllrrrl case22llrlllrrrr

theorem case22llrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) 5 6090) :=
  EmptyBox.join 5 13581 case22llrlllrrl case22llrlllrrr

theorem case22llrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) 2 9099) :=
  EmptyBox.join 5 6090 case22llrlllrl case22llrlllrr

theorem case22llrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 28 92558) :=
  EmptyBox.join 2 9099 case22llrllll case22llrlllr

theorem case22llrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) :=
  EmptyBox.join 28 92558 case22llrlll case22llrllr

theorem case22llrlrlrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) 29 74746) 2 9503) 3 22941) 19 15630) 28 90438) :=
  EmptyBox.join 2 12971 case22llrlrlrllrllll case22llrlrlrllrlllr

theorem case22llrlrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) 29 74746) 2 9503) 3 22941) 19 15630) :=
  EmptyBox.join 28 90438 case22llrlrlrllrlll case22llrlrlrllrllr

theorem case22llrlrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) 29 74746) 2 9503) 3 22941) :=
  EmptyBox.join 19 15630 case22llrlrlrllrll case22llrlrlrllrlr

theorem case22llrlrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) 29 74746) 2 9503) :=
  EmptyBox.join 3 22941 case22llrlrlrllrl case22llrlrlrllrr

theorem case22llrlrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) 29 74746) :=
  EmptyBox.join 2 9503 case22llrlrlrlll case22llrlrlrllr

theorem case22llrlrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) 20 10722) :=
  EmptyBox.join 29 74746 case22llrlrlrll case22llrlrlrlr

theorem case22llrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) 5 11023) :=
  EmptyBox.join 20 10722 case22llrlrlrl case22llrlrlrr

theorem case22llrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) 29 93754) :=
  EmptyBox.join 5 11023 case22llrlrll case22llrlrlr

theorem case22llrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) 29 48790) :=
  EmptyBox.join 29 93754 case22llrlrl case22llrlrr

theorem case22llrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) 3 26025) :=
  EmptyBox.join 29 48790 case22llrll case22llrlr

theorem case22llr : EmptyBox (config 16 22) (setLo (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) 4 11023) :=
  EmptyBox.join 3 26025 case22llrl case22llrr

theorem case22ll : EmptyBox (config 16 22) (setHi (setHi (seed (config 16 22)) 4 19005) 5 19005) :=
  EmptyBox.join 4 11023 case22lll case22llr

theorem case22lrlllrrlllrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) 20 11438) 5 23635) 3 21280) 20 8202) 19 8231) :=
  EmptyBox.join 20 4637 case22lrlllrrlllrlrllllll case22lrlllrrlllrlrlllllr

theorem case22lrlllrrlllrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) 20 11438) 5 23635) 3 21280) 20 8202) :=
  EmptyBox.join 19 8231 case22lrlllrrlllrlrlllll case22lrlllrrlllrlrllllr

theorem case22lrlllrrlllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) 20 11438) 5 23635) 3 21280) :=
  EmptyBox.join 20 8202 case22lrlllrrlllrlrllll case22lrlllrrlllrlrlllr

theorem case22lrlllrrlllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) 20 11438) 5 23635) :=
  EmptyBox.join 3 21280 case22lrlllrrlllrlrlll case22lrlllrrlllrlrllr

theorem case22lrlllrrlllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) 20 11438) :=
  EmptyBox.join 5 23635 case22lrlllrrlllrlrll case22lrlllrrlllrlrlr

theorem case22lrlllrrlllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) 2 13414) :=
  EmptyBox.join 20 11438 case22lrlllrrlllrlrl case22lrlllrrlllrlrr

theorem case22lrlllrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) 28 91028) :=
  EmptyBox.join 2 13414 case22lrlllrrlllrll case22lrlllrrlllrlr

theorem case22lrlllrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) 2 9312) :=
  EmptyBox.join 28 91028 case22lrlllrrlllrl case22lrlllrrlllrr

theorem case22lrlllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 24826) :=
  EmptyBox.join 2 9312 case22lrlllrrllll case22lrlllrrlllr

theorem case22lrlllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) :=
  EmptyBox.join 3 24826 case22lrlllrrlll case22lrlllrrllr

theorem case22lrlllrrlrllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 2 14292) 3 19457) :=
  EmptyBox.join 1 23954 case22lrlllrrlrllrllllll case22lrlllrrlrllrlllllr

theorem case22lrlllrrlrllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 2 14292) :=
  EmptyBox.join 3 19457 case22lrlllrrlrllrlllll case22lrlllrrlrllrllllr

theorem case22lrlllrrlrllrlllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 2 14292) 1 24463) 20 7242) :=
  EmptyBox.join 4 16894 case22lrlllrrlrllrlllrlll case22lrlllrrlrllrlllrllr

theorem case22lrlllrrlrllrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 2 14292) 1 24463) :=
  EmptyBox.join 20 7242 case22lrlllrrlrllrlllrll case22lrlllrrlrllrlllrlr

theorem case22lrlllrrlrllrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 2 14292) :=
  EmptyBox.join 1 24463 case22lrlllrrlrllrlllrl case22lrlllrrlrllrlllrr

theorem case22lrlllrrlrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) :=
  EmptyBox.join 2 14292 case22lrlllrrlrllrllll case22lrlllrrlrllrlllr

theorem case22lrlllrrlrllrllrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 20 9602) 2 14376) 19 8468) 4 16894) :=
  EmptyBox.join 1 25667 case22lrlllrrlrllrllrlrlrl case22lrlllrrlrllrllrlrlrr

theorem case22lrlllrrlrllrllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 20 9602) 2 14376) 19 8468) :=
  EmptyBox.join 4 16894 case22lrlllrrlrllrllrlrll case22lrlllrrlrllrllrlrlr

theorem case22lrlllrrlrllrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 20 9602) 2 14376) :=
  EmptyBox.join 19 8468 case22lrlllrrlrllrllrlrl case22lrlllrrlrllrllrlrr

theorem case22lrlllrrlrllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) 20 9602) :=
  EmptyBox.join 2 14376 case22lrlllrrlrllrllrll case22lrlllrrlrllrllrlr

theorem case22lrlllrrlrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) 5 21447) :=
  EmptyBox.join 20 9602 case22lrlllrrlrllrllrl case22lrlllrrlrllrllrr

theorem case22lrlllrrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) 28 85371) :=
  EmptyBox.join 5 21447 case22lrlllrrlrllrlll case22lrlllrrlrllrllr

theorem case22lrlllrrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) 3 21682) :=
  EmptyBox.join 28 85371 case22lrlllrrlrllrll case22lrlllrrlrllrlr

theorem case22lrlllrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 12085) :=
  EmptyBox.join 3 21682 case22lrlllrrlrllrl case22lrlllrrlrllrr

theorem case22lrlllrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) :=
  EmptyBox.join 2 12085 case22lrlllrrlrlll case22lrlllrrlrllr

theorem case22lrlllrrlrlrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 9151) 29 19653) 20 7293) 28 83512) :=
  EmptyBox.join 3 22099 case22lrlllrrlrlrrrrll case22lrlllrrlrlrrrrlr

theorem case22lrlllrrlrlrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 9151) 29 19653) 20 7293) :=
  EmptyBox.join 28 83512 case22lrlllrrlrlrrrrl case22lrlllrrlrlrrrrr

theorem case22lrlllrrlrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 9151) 29 19653) :=
  EmptyBox.join 20 7293 case22lrlllrrlrlrrrl case22lrlllrrlrlrrrr

theorem case22lrlllrrlrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) 2 9151) :=
  EmptyBox.join 29 19653 case22lrlllrrlrlrrl case22lrlllrrlrlrrr

theorem case22lrlllrrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) 5 23635) :=
  EmptyBox.join 2 9151 case22lrlllrrlrlrl case22lrlllrrlrlrr

theorem case22lrlllrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) 3 26237) :=
  EmptyBox.join 5 23635 case22lrlllrrlrll case22lrlllrrlrlr

theorem case22lrlllrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 4 15366) :=
  EmptyBox.join 3 26237 case22lrlllrrlrl case22lrlllrrlrr

theorem case22lrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) :=
  EmptyBox.join 4 15366 case22lrlllrrll case22lrlllrrlr

theorem case22lrlllrrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 29 19653) 29 25319) 3 26653) :=
  EmptyBox.join 29 28658 case22lrlllrrrrrll case22lrlllrrrrrlr

theorem case22lrlllrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 29 19653) 29 25319) :=
  EmptyBox.join 3 26653 case22lrlllrrrrrl case22lrlllrrrrrr

theorem case22lrlllrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) 29 19653) :=
  EmptyBox.join 29 25319 case22lrlllrrrrl case22lrlllrrrrr

theorem case22lrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) 5 26988) :=
  EmptyBox.join 29 19653 case22lrlllrrrl case22lrlllrrrr

theorem case22lrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) 4 11023) :=
  EmptyBox.join 5 26988 case22lrlllrrl case22lrlllrrr

theorem case22lrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6148) :=
  EmptyBox.join 4 11023 case22lrlllrl case22lrlllrr

theorem case22lrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) :=
  EmptyBox.join 2 6148 case22lrllll case22lrlllr

theorem case22lrllrrllrllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) 5 23310) 2 12248) 3 24551) 5 21170) 28 84427) :=
  EmptyBox.join 1 25749 case22lrllrrllrllrlrllll case22lrllrrllrllrlrlllr

theorem case22lrllrrllrllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) 5 23310) 2 12248) 3 24551) 5 21170) :=
  EmptyBox.join 28 84427 case22lrllrrllrllrlrlll case22lrllrrllrllrlrllr

theorem case22lrllrrllrllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) 5 23310) 2 12248) 3 24551) :=
  EmptyBox.join 5 21170 case22lrllrrllrllrlrll case22lrllrrllrllrlrlr

theorem case22lrllrrllrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) 5 23310) 2 12248) :=
  EmptyBox.join 3 24551 case22lrllrrllrllrlrl case22lrllrrllrllrlrr

theorem case22lrllrrllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) 5 23310) :=
  EmptyBox.join 2 12248 case22lrllrrllrllrll case22lrllrrllrllrlr

theorem case22lrllrrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 4 15653) :=
  EmptyBox.join 5 23310 case22lrllrrllrllrl case22lrllrrllrllrr

theorem case22lrllrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) :=
  EmptyBox.join 4 15653 case22lrllrrllrlll case22lrllrrllrllr

theorem case22lrllrrllrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 2 12248) 5 23310) 20 10981) :=
  EmptyBox.join 4 15653 case22lrllrrllrlrrlll case22lrllrrllrlrrllr

theorem case22lrllrrllrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 2 12248) 5 23310) :=
  EmptyBox.join 20 10981 case22lrllrrllrlrrll case22lrllrrllrlrrlr

theorem case22lrllrrllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) 2 12248) :=
  EmptyBox.join 5 23310 case22lrllrrllrlrrl case22lrllrrllrlrrr

theorem case22lrllrrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) 29 39586) :=
  EmptyBox.join 2 12248 case22lrllrrllrlrl case22lrllrrllrlrr

theorem case22lrllrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) 5 26427) :=
  EmptyBox.join 29 39586 case22lrllrrllrll case22lrllrrllrlr

theorem case22lrllrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) 4 11023) :=
  EmptyBox.join 5 26427 case22lrllrrllrl case22lrllrrllrr

theorem case22lrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) 29 48484) :=
  EmptyBox.join 4 11023 case22lrllrrlll case22lrllrrllr

theorem case22lrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) 3 27890) :=
  EmptyBox.join 29 48484 case22lrllrrll case22lrllrrlr

theorem case22lrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) 2 6537) :=
  EmptyBox.join 3 27890 case22lrllrrl case22lrllrrr

theorem case22lrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) 29 33143) :=
  EmptyBox.join 2 6537 case22lrllrl case22lrllrr

theorem case22lrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) 20 16658) :=
  EmptyBox.join 29 33143 case22lrlll case22lrllr

theorem case22lrl : EmptyBox (config 16 22) (setHi (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) 29 69669) :=
  EmptyBox.join 20 16658 case22lrll case22lrlr

theorem case22lr : EmptyBox (config 16 22) (setLo (setHi (seed (config 16 22)) 4 19005) 5 19005) :=
  EmptyBox.join 29 69669 case22lrl case22lrr

theorem case22l : EmptyBox (config 16 22) (setHi (seed (config 16 22)) 4 19005) :=
  EmptyBox.join 5 19005 case22ll case22lr

theorem case22rlllllrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) 4 24785) 20 11386) 2 5512) 29 28728) 29 37763) :=
  EmptyBox.join 5 15219 case22rlllllrlllrrrl case22rlllllrlllrrrr

theorem case22rlllllrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) 4 24785) 20 11386) 2 5512) 29 28728) :=
  EmptyBox.join 29 37763 case22rlllllrlllrrl case22rlllllrlllrrr

theorem case22rlllllrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) 4 24785) 20 11386) 2 5512) :=
  EmptyBox.join 29 28728 case22rlllllrlllrl case22rlllllrlllrr

theorem case22rlllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) 4 24785) 20 11386) :=
  EmptyBox.join 2 5512 case22rlllllrllll case22rlllllrlllr

theorem case22rlllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) 4 24785) :=
  EmptyBox.join 20 11386 case22rlllllrlll case22rlllllrllr

theorem case22rlllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) 3 21478) :=
  EmptyBox.join 4 24785 case22rlllllrll case22rlllllrlr

theorem case22rlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) 5 9990) :=
  EmptyBox.join 3 21478 case22rlllllrl case22rlllllrr

theorem case22rlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 19005) :=
  EmptyBox.join 5 9990 case22rllllll case22rlllllr

theorem case22rllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) :=
  EmptyBox.join 5 19005 case22rlllll case22rllllr

theorem case22rlllrrllllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 20 8261) :=
  EmptyBox.join 4 21442 case22rlllrrllllllrlll case22rlllrrllllllrllr

theorem case22rlllrrllllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) :=
  EmptyBox.join 20 8261 case22rlllrrllllllrll case22rlllrrllllllrlr

theorem case22rlllrrllllllrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) 3 19376) 5 20424) 2 10963) :=
  EmptyBox.join 1 23265 case22rlllrrllllllrrllllrl case22rlllrrllllllrrllllrr

theorem case22rlllrrllllllrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) 3 19376) 5 20424) :=
  EmptyBox.join 2 10963 case22rlllrrllllllrrlllll case22rlllrrllllllrrllllr

theorem case22rlllrrllllllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) 3 19376) :=
  EmptyBox.join 5 20424 case22rlllrrllllllrrllll case22rlllrrllllllrrlllr

theorem case22rlllrrllllllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) :=
  EmptyBox.join 3 19376 case22rlllrrllllllrrlll case22rlllrrllllllrrllr

theorem case22rlllrrllllllrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) 3 19193) 5 20339) :=
  EmptyBox.join 2 10811 case22rlllrrllllllrrlrlll case22rlllrrllllllrrlrllr

theorem case22rlllrrllllllrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) 3 19193) :=
  EmptyBox.join 5 20339 case22rlllrrllllllrrlrll case22rlllrrllllllrrlrlr

theorem case22rlllrrllllllrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 4 21442) :=
  EmptyBox.join 3 19193 case22rlllrrllllllrrlrl case22rlllrrllllllrrlrr

theorem case22rlllrrllllllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) :=
  EmptyBox.join 4 21442 case22rlllrrllllllrrll case22rlllrrllllllrrlr

theorem case22rlllrrllllllrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) 1 23265) :=
  EmptyBox.join 4 21442 case22rlllrrllllllrrrrl case22rlllrrllllllrrrrr

theorem case22rlllrrllllllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) 29 37154) :=
  EmptyBox.join 1 23265 case22rlllrrllllllrrrl case22rlllrrllllllrrrr

theorem case22rlllrrllllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) 5 17415) :=
  EmptyBox.join 29 37154 case22rlllrrllllllrrl case22rlllrrllllllrrr

theorem case22rlllrrllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) 29 28728) :=
  EmptyBox.join 5 17415 case22rlllrrllllllrl case22rlllrrllllllrr

theorem case22rlllrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 12132) :=
  EmptyBox.join 29 28728 case22rlllrrlllllll case22rlllrrllllllr

theorem case22rlllrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) :=
  EmptyBox.join 20 12132 case22rlllrrllllll case22rlllrrlllllr

theorem case22rlllrrllllrlllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) 4 20029) 3 21131) :=
  EmptyBox.join 1 23265 case22rlllrrllllrlllrrllll case22rlllrrllllrlllrrlllr

theorem case22rlllrrllllrlllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) 4 20029) :=
  EmptyBox.join 3 21131 case22rlllrrllllrlllrrlll case22rlllrrllllrlllrrllr

theorem case22rlllrrllllrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) :=
  EmptyBox.join 4 20029 case22rlllrrllllrlllrrll case22rlllrrllllrlllrrlr

theorem case22rlllrrllllrlllrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) 1 23951) 2 14252) :=
  EmptyBox.join 4 20029 case22rlllrrllllrlllrrrlrl case22rlllrrllllrlllrrrlrr

theorem case22rlllrrllllrlllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) 1 23951) :=
  EmptyBox.join 2 14252 case22rlllrrllllrlllrrrll case22rlllrrllllrlllrrrlr

theorem case22rlllrrllllrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) 5 21237) :=
  EmptyBox.join 1 23951 case22rlllrrllllrlllrrrl case22rlllrrllllrlllrrrr

theorem case22rlllrrllllrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) 5 19233) :=
  EmptyBox.join 5 21237 case22rlllrrllllrlllrrl case22rlllrrllllrlllrrr

theorem case22rlllrrllllrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 13961) :=
  EmptyBox.join 5 19233 case22rlllrrllllrlllrl case22rlllrrllllrlllrr

theorem case22rlllrrllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) :=
  EmptyBox.join 5 13961 case22rlllrrllllrllll case22rlllrrllllrlllr

theorem case22rlllrrllllrllrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) 5 13547) 5 19059) :=
  EmptyBox.join 1 25104 case22rlllrrllllrllrllrrl case22rlllrrllllrllrllrrr

theorem case22rlllrrllllrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) 5 13547) :=
  EmptyBox.join 5 19059 case22rlllrrllllrllrllrl case22rlllrrllllrllrllrr

theorem case22rlllrrllllrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) :=
  EmptyBox.join 5 13547 case22rlllrrllllrllrlll case22rlllrrllllrllrllr

theorem case22rlllrrllllrllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) 5 15110) :=
  EmptyBox.join 1 25451 case22rlllrrllllrllrlrrl case22rlllrrllllrllrlrrr

theorem case22rlllrrllllrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) :=
  EmptyBox.join 5 15110 case22rlllrrllllrllrlrl case22rlllrrllllrllrlrr

theorem case22rlllrrllllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) :=
  EmptyBox.join 2 14069 case22rlllrrllllrllrll case22rlllrrllllrllrlr

theorem case22rlllrrllllrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 2 14069) :=
  EmptyBox.join 5 17415 case22rlllrrllllrllrrll case22rlllrrllllrllrrlr

theorem case22rlllrrllllrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) :=
  EmptyBox.join 2 14069 case22rlllrrllllrllrrl case22rlllrrllllrllrrr

theorem case22rlllrrllllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) :=
  EmptyBox.join 29 37154 case22rlllrrllllrllrl case22rlllrrllllrllrr

theorem case22rlllrrllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) :=
  EmptyBox.join 29 28728 case22rlllrrllllrlll case22rlllrrllllrllr

theorem case22rlllrrllllrlrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 16232) 3 20811) 2 14069) 5 20187) 19 6343) :=
  EmptyBox.join 4 22855 case22rlllrrllllrlrlrllrll case22rlllrrllllrlrlrllrlr

theorem case22rlllrrllllrlrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 16232) 3 20811) 2 14069) 5 20187) :=
  EmptyBox.join 19 6343 case22rlllrrllllrlrlrllrl case22rlllrrllllrlrlrllrr

theorem case22rlllrrllllrlrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 16232) 3 20811) 2 14069) :=
  EmptyBox.join 5 20187 case22rlllrrllllrlrlrlll case22rlllrrllllrlrlrllr

theorem case22rlllrrllllrlrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 16232) 3 20811) :=
  EmptyBox.join 2 14069 case22rlllrrllllrlrlrll case22rlllrrllllrlrlrlr

theorem case22rlllrrllllrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 5 16232) :=
  EmptyBox.join 3 20811 case22rlllrrllllrlrlrl case22rlllrrllllrlrlrr

theorem case22rlllrrllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) :=
  EmptyBox.join 5 16232 case22rlllrrllllrlrll case22rlllrrllllrlrlr

theorem case22rlllrrllllrlrrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) 1 24965) 5 19781) 3 19193) 19 9779) :=
  EmptyBox.join 4 22855 case22rlllrrllllrlrrlrllrlll case22rlllrrllllrlrrlrllrllr

theorem case22rlllrrllllrlrrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) 1 24965) 5 19781) 3 19193) :=
  EmptyBox.join 19 9779 case22rlllrrllllrlrrlrllrll case22rlllrrllllrlrrlrllrlr

theorem case22rlllrrllllrlrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) 1 24965) 5 19781) :=
  EmptyBox.join 3 19193 case22rlllrrllllrlrrlrllrl case22rlllrrllllrlrrlrllrr

theorem case22rlllrrllllrlrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) 1 24965) :=
  EmptyBox.join 5 19781 case22rlllrrllllrlrrlrlll case22rlllrrllllrlrrlrllr

theorem case22rlllrrllllrlrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) :=
  EmptyBox.join 1 24965 case22rlllrrllllrlrrlrll case22rlllrrllllrlrrlrlr

theorem case22rlllrrllllrlrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) 2 14069) :=
  EmptyBox.join 19 10609 case22rlllrrllllrlrrlrrl case22rlllrrllllrlrrlrrr

theorem case22rlllrrllllrlrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 15266) :=
  EmptyBox.join 2 14069 case22rlllrrllllrlrrlrl case22rlllrrllllrlrrlrr

theorem case22rlllrrllllrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) :=
  EmptyBox.join 5 15266 case22rlllrrllllrlrrll case22rlllrrllllrlrrlr

theorem case22rlllrrllllrlrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) 5 14263) :=
  EmptyBox.join 1 25505 case22rlllrrllllrlrrrrl case22rlllrrllllrlrrrrr

theorem case22rlllrrllllrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) 29 37154) :=
  EmptyBox.join 5 14263 case22rlllrrllllrlrrrl case22rlllrrllllrlrrrr

theorem case22rlllrrllllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) 29 28728) :=
  EmptyBox.join 29 37154 case22rlllrrllllrlrrl case22rlllrrllllrlrrr

theorem case22rlllrrllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) 4 21442) :=
  EmptyBox.join 29 28728 case22rlllrrllllrlrl case22rlllrrllllrlrr

theorem case22rlllrrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) 20 11349) :=
  EmptyBox.join 4 21442 case22rlllrrllllrll case22rlllrrllllrlr

theorem case22rlllrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 2 12393) :=
  EmptyBox.join 20 11349 case22rlllrrllllrl case22rlllrrllllrr

theorem case22rlllrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) :=
  EmptyBox.join 2 12393 case22rlllrrlllll case22rlllrrllllr

theorem case22rlllrrlllrlrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 29 28728) :=
  EmptyBox.join 29 37154 case22rlllrrlllrlrlllrl case22rlllrrlllrlrlllrr

theorem case22rlllrrlllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) :=
  EmptyBox.join 29 28728 case22rlllrrlllrlrllll case22rlllrrlllrlrlllr

theorem case22rlllrrlllrlrllrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 1 24399) 20 5268) 20 2680) 3 18534) 19 7846) :=
  EmptyBox.join 2 14069 case22rlllrrlllrlrllrllrlll case22rlllrrlllrlrllrllrllr

theorem case22rlllrrlllrlrllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 1 24399) 20 5268) 20 2680) 3 18534) :=
  EmptyBox.join 19 7846 case22rlllrrlllrlrllrllrll case22rlllrrlllrlrllrllrlr

theorem case22rlllrrlllrlrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 1 24399) 20 5268) 20 2680) :=
  EmptyBox.join 3 18534 case22rlllrrlllrlrllrllrl case22rlllrrlllrlrllrllrr

theorem case22rlllrrlllrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 1 24399) 20 5268) :=
  EmptyBox.join 20 2680 case22rlllrrlllrlrllrlll case22rlllrrlllrlrllrllr

theorem case22rlllrrlllrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) 1 24399) :=
  EmptyBox.join 20 5268 case22rlllrrlllrlrllrll case22rlllrrlllrlrllrlr

theorem case22rlllrrlllrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) 2 12393) :=
  EmptyBox.join 1 24399 case22rlllrrlllrlrllrl case22rlllrrlllrlrllrr

theorem case22rlllrrlllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 11836) :=
  EmptyBox.join 2 12393 case22rlllrrlllrlrlll case22rlllrrlllrlrllr

theorem case22rlllrrlllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) :=
  EmptyBox.join 20 11836 case22rlllrrlllrlrll case22rlllrrlllrlrlr

theorem case22rlllrrlllrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) 20 12208) :=
  EmptyBox.join 2 12490 case22rlllrrlllrlrrll case22rlllrrlllrlrrlr

theorem case22rlllrrlllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) 4 28151) :=
  EmptyBox.join 20 12208 case22rlllrrlllrlrrl case22rlllrrlllrlrrr

theorem case22rlllrrlllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) 5 14801) :=
  EmptyBox.join 4 28151 case22rlllrrlllrlrl case22rlllrrlllrlrr

theorem case22rlllrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) 19 17451) :=
  EmptyBox.join 5 14801 case22rlllrrlllrll case22rlllrrlllrlr

theorem case22rlllrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) 4 24807) :=
  EmptyBox.join 19 17451 case22rlllrrlllrl case22rlllrrlllrr

theorem case22rlllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) 28 81719) :=
  EmptyBox.join 4 24807 case22rlllrrllll case22rlllrrlllr

theorem case22rlllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 3 23071) :=
  EmptyBox.join 28 81719 case22rlllrrlll case22rlllrrllr

theorem case22rlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) :=
  EmptyBox.join 3 23071 case22rlllrrll case22rlllrrlr

theorem case22rlllrrrlllllllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) 20 8872) 19 7301) :=
  EmptyBox.join 5 24707 case22rlllrrrlllllllrlllll case22rlllrrrlllllllrllllr

theorem case22rlllrrrlllllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) 20 8872) :=
  EmptyBox.join 19 7301 case22rlllrrrlllllllrllll case22rlllrrrlllllllrlllr

theorem case22rlllrrrlllllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) :=
  EmptyBox.join 20 8872 case22rlllrrrlllllllrlll case22rlllrrrlllllllrllr

theorem case22rlllrrrlllllllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) 5 24565) 20 7866) :=
  EmptyBox.join 4 21026 case22rlllrrrlllllllrlrlll case22rlllrrrlllllllrlrllr

theorem case22rlllrrrlllllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) 5 24565) :=
  EmptyBox.join 20 7866 case22rlllrrrlllllllrlrll case22rlllrrrlllllllrlrlr

theorem case22rlllrrrlllllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) 4 20284) :=
  EmptyBox.join 5 24565 case22rlllrrrlllllllrlrl case22rlllrrrlllllllrlrr

theorem case22rlllrrrlllllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) 1 24679) :=
  EmptyBox.join 4 20284 case22rlllrrrlllllllrll case22rlllrrrlllllllrlr

theorem case22rlllrrrlllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) 2 13494) :=
  EmptyBox.join 1 24679 case22rlllrrrlllllllrl case22rlllrrrlllllllrr

theorem case22rlllrrrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 3 22023) :=
  EmptyBox.join 2 13494 case22rlllrrrllllllll case22rlllrrrlllllllr

theorem case22rlllrrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) :=
  EmptyBox.join 3 22023 case22rlllrrrlllllll case22rlllrrrllllllr

theorem case22rlllrrrlllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 20 13683) 4 20302) :=
  EmptyBox.join 3 22023 case22rlllrrrlllllrlrl case22rlllrrrlllllrlrr

theorem case22rlllrrrlllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) 20 13683) :=
  EmptyBox.join 4 20302 case22rlllrrrlllllrll case22rlllrrrlllllrlr

theorem case22rlllrrrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) 5 26320) :=
  EmptyBox.join 20 13683 case22rlllrrrlllllrl case22rlllrrrlllllrr

theorem case22rlllrrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 28 80069) :=
  EmptyBox.join 5 26320 case22rlllrrrllllll case22rlllrrrlllllr

theorem case22rlllrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) :=
  EmptyBox.join 28 80069 case22rlllrrrlllll case22rlllrrrllllr

theorem case22rlllrrrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 20 8873) 2 12073) :=
  EmptyBox.join 4 20284 case22rlllrrrlllrrrl case22rlllrrrlllrrrr

theorem case22rlllrrrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) 20 8873) :=
  EmptyBox.join 2 12073 case22rlllrrrlllrrl case22rlllrrrlllrrr

theorem case22rlllrrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 5 28687) :=
  EmptyBox.join 20 8873 case22rlllrrrlllrl case22rlllrrrlllrr

theorem case22rlllrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) :=
  EmptyBox.join 5 28687 case22rlllrrrllll case22rlllrrrlllr

theorem case22rlllrrrllrllllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 19 9082) 2 13494) 5 24716) :=
  EmptyBox.join 2 14738 case22rlllrrrllrllllllrrl case22rlllrrrllrllllllrrr

theorem case22rlllrrrllrllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 19 9082) 2 13494) :=
  EmptyBox.join 5 24716 case22rlllrrrllrllllllrl case22rlllrrrllrllllllrr

theorem case22rlllrrrllrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 19 9082) :=
  EmptyBox.join 2 13494 case22rlllrrrllrlllllll case22rlllrrrllrllllllr

theorem case22rlllrrrllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) :=
  EmptyBox.join 19 9082 case22rlllrrrllrllllll case22rlllrrrllrlllllr

theorem case22rlllrrrllrllllrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 5 24788) 19 9023) 2 13321) 1 27427) 20 8132) :=
  EmptyBox.join 4 24772 case22rlllrrrllrllllrrlrlll case22rlllrrrllrllllrrlrllr

theorem case22rlllrrrllrllllrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 5 24788) 19 9023) 2 13321) 1 27427) :=
  EmptyBox.join 20 8132 case22rlllrrrllrllllrrlrll case22rlllrrrllrllllrrlrlr

theorem case22rlllrrrllrllllrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 5 24788) 19 9023) 2 13321) :=
  EmptyBox.join 1 27427 case22rlllrrrllrllllrrlrl case22rlllrrrllrllllrrlrr

theorem case22rlllrrrllrllllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 5 24788) 19 9023) :=
  EmptyBox.join 2 13321 case22rlllrrrllrllllrrll case22rlllrrrllrllllrrlr

theorem case22rlllrrrllrllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) 5 24788) :=
  EmptyBox.join 19 9023 case22rlllrrrllrllllrrl case22rlllrrrllrllllrrr

theorem case22rlllrrrllrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) 4 23773) :=
  EmptyBox.join 5 24788 case22rlllrrrllrllllrl case22rlllrrrllrllllrr

theorem case22rlllrrrllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 3 22779) :=
  EmptyBox.join 4 23773 case22rlllrrrllrlllll case22rlllrrrllrllllr

theorem case22rlllrrrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) :=
  EmptyBox.join 3 22779 case22rlllrrrllrllll case22rlllrrrllrlllr

theorem case22rlllrrrllrllrlllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) 1 25103) 20 10185) 5 27499) 19 7596) :=
  EmptyBox.join 4 22774 case22rlllrrrllrllrlllrlllll case22rlllrrrllrllrlllrllllr

theorem case22rlllrrrllrllrlllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) 1 25103) 20 10185) 5 27499) :=
  EmptyBox.join 19 7596 case22rlllrrrllrllrlllrllll case22rlllrrrllrllrlllrlllr

theorem case22rlllrrrllrllrlllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) 1 25103) 20 10185) 5 27499) :=
  EmptyBox.join 4 22774 case22rlllrrrllrllrlllrllrl case22rlllrrrllrllrlllrllrr

theorem case22rlllrrrllrllrlllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) 1 25103) 20 10185) :=
  EmptyBox.join 5 27499 case22rlllrrrllrllrlllrlll case22rlllrrrllrllrlllrllr

theorem case22rlllrrrllrllrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) 1 25103) :=
  EmptyBox.join 20 10185 case22rlllrrrllrllrlllrll case22rlllrrrllrllrlllrlr

theorem case22rlllrrrllrllrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) 2 13494) :=
  EmptyBox.join 1 25103 case22rlllrrrllrllrlllrl case22rlllrrrllrllrlllrr

theorem case22rlllrrrllrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) 3 21779) :=
  EmptyBox.join 2 13494 case22rlllrrrllrllrllll case22rlllrrrllrllrlllr

theorem case22rlllrrrllrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 19 10869) :=
  EmptyBox.join 3 21779 case22rlllrrrllrllrlll case22rlllrrrllrllrllr

theorem case22rlllrrrllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) :=
  EmptyBox.join 19 10869 case22rlllrrrllrllrll case22rlllrrrllrllrlr

theorem case22rlllrrrllrllrrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) 20 10539) 2 14744) 19 8380) 3 20139) :=
  EmptyBox.join 3 18562 case22rlllrrrllrllrrlrllllll case22rlllrrrllrllrrlrlllllr

theorem case22rlllrrrllrllrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) 20 10539) 2 14744) 19 8380) :=
  EmptyBox.join 3 20139 case22rlllrrrllrllrrlrlllll case22rlllrrrllrllrrlrllllr

theorem case22rlllrrrllrllrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) 20 10539) 2 14744) :=
  EmptyBox.join 19 8380 case22rlllrrrllrllrrlrllll case22rlllrrrllrllrrlrlllr

theorem case22rlllrrrllrllrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) 20 10539) 2 14744) :=
  EmptyBox.join 3 19399 case22rlllrrrllrllrrlrllrl case22rlllrrrllrllrrlrllrr

theorem case22rlllrrrllrllrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) 20 10539) :=
  EmptyBox.join 2 14744 case22rlllrrrllrllrrlrlll case22rlllrrrllrllrrlrllr

theorem case22rlllrrrllrllrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) 1 24897) :=
  EmptyBox.join 20 10539 case22rlllrrrllrllrrlrll case22rlllrrrllrllrrlrlr

theorem case22rlllrrrllrllrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) 2 13494) :=
  EmptyBox.join 1 24897 case22rlllrrrllrllrrlrl case22rlllrrrllrllrrlrr

theorem case22rlllrrrllrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) 3 22858) :=
  EmptyBox.join 2 13494 case22rlllrrrllrllrrll case22rlllrrrllrllrrlr

theorem case22rlllrrrllrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) 4 23773) :=
  EmptyBox.join 3 22858 case22rlllrrrllrllrrl case22rlllrrrllrllrrr

theorem case22rlllrrrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 5 26320) :=
  EmptyBox.join 4 23773 case22rlllrrrllrllrl case22rlllrrrllrllrr

theorem case22rlllrrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) :=
  EmptyBox.join 5 26320 case22rlllrrrllrlll case22rlllrrrllrllr

theorem case22rlllrrrllrlrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12692) :=
  EmptyBox.join 5 31054 case22rlllrrrllrlrrlllrl case22rlllrrrllrlrrlllrr

theorem case22rlllrrrllrlrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) :=
  EmptyBox.join 2 12692 case22rlllrrrllrlrrllll case22rlllrrrllrlrrlllr

theorem case22rlllrrrllrlrrllrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) 3 23233) 4 24772) 1 24653) 19 7342) :=
  EmptyBox.join 5 29994 case22rlllrrrllrlrrllrrllrlll case22rlllrrrllrlrrllrrllrllr

theorem case22rlllrrrllrlrrllrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) 3 23233) 4 24772) 1 24653) :=
  EmptyBox.join 19 7342 case22rlllrrrllrlrrllrrllrll case22rlllrrrllrlrrllrrllrlr

theorem case22rlllrrrllrlrrllrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) 3 23233) 4 24772) :=
  EmptyBox.join 1 24653 case22rlllrrrllrlrrllrrllrl case22rlllrrrllrlrrllrrllrr

theorem case22rlllrrrllrlrrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) 3 23233) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrllrrlll case22rlllrrrllrlrrllrrllr

theorem case22rlllrrrllrlrrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) :=
  EmptyBox.join 3 23233 case22rlllrrrllrlrrllrrll case22rlllrrrllrlrrllrrlr

theorem case22rlllrrrllrlrrllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) 5 31054) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrllrrrl case22rlllrrrllrlrrllrrrr

theorem case22rlllrrrllrlrrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) 2 12179) :=
  EmptyBox.join 5 31054 case22rlllrrrllrlrrllrrl case22rlllrrrllrlrrllrrr

theorem case22rlllrrrllrlrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) 4 23773) :=
  EmptyBox.join 2 12179 case22rlllrrrllrlrrllrl case22rlllrrrllrlrrllrr

theorem case22rlllrrrllrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 19 10611) :=
  EmptyBox.join 4 23773 case22rlllrrrllrlrrlll case22rlllrrrllrlrrllr

theorem case22rlllrrrllrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) :=
  EmptyBox.join 19 10611 case22rlllrrrllrlrrll case22rlllrrrllrlrrlr

theorem case22rlllrrrllrlrrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 19 11359) 5 31054) 2 12309) :=
  EmptyBox.join 3 22023 case22rlllrrrllrlrrrllllrl case22rlllrrrllrlrrrllllrr

theorem case22rlllrrrllrlrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 19 11359) 5 31054) :=
  EmptyBox.join 2 12309 case22rlllrrrllrlrrrlllll case22rlllrrrllrlrrrllllr

theorem case22rlllrrrllrlrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 19 11359) :=
  EmptyBox.join 5 31054 case22rlllrrrllrlrrrllll case22rlllrrrllrlrrrlllr

theorem case22rlllrrrllrlrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) :=
  EmptyBox.join 19 11359 case22rlllrrrllrlrrrlll case22rlllrrrllrlrrrllr

theorem case22rlllrrrllrlrrrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 2 11728) 5 30951) 20 14259) :=
  EmptyBox.join 1 24419 case22rlllrrrllrlrrrlrrlll case22rlllrrrllrlrrrlrrllr

theorem case22rlllrrrllrlrrrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 2 11728) 5 30951) :=
  EmptyBox.join 20 14259 case22rlllrrrllrlrrrlrrll case22rlllrrrllrlrrrlrrlr

theorem case22rlllrrrllrlrrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) 2 11728) :=
  EmptyBox.join 5 30951 case22rlllrrrllrlrrrlrrl case22rlllrrrllrlrrrlrrr

theorem case22rlllrrrllrlrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 29 24311) :=
  EmptyBox.join 2 11728 case22rlllrrrllrlrrrlrl case22rlllrrrllrlrrrlrr

theorem case22rlllrrrllrlrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) :=
  EmptyBox.join 29 24311 case22rlllrrrllrlrrrll case22rlllrrrllrlrrrlr

theorem case22rlllrrrllrlrrrrllrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) 3 21615) 2 14333) 4 24772) 1 27434) 19 7125) :=
  EmptyBox.join 5 29728 case22rlllrrrllrlrrrrllrllrrlll case22rlllrrrllrlrrrrllrllrrllr

theorem case22rlllrrrllrlrrrrllrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) 3 21615) 2 14333) 4 24772) 1 27434) :=
  EmptyBox.join 19 7125 case22rlllrrrllrlrrrrllrllrrll case22rlllrrrllrlrrrrllrllrrlr

theorem case22rlllrrrllrlrrrrllrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) 3 21615) 2 14333) 4 24772) :=
  EmptyBox.join 1 27434 case22rlllrrrllrlrrrrllrllrrl case22rlllrrrllrlrrrrllrllrrr

theorem case22rlllrrrllrlrrrrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) 3 21615) 2 14333) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrrrllrllrl case22rlllrrrllrlrrrrllrllrr

theorem case22rlllrrrllrlrrrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) 3 21615) :=
  EmptyBox.join 2 14333 case22rlllrrrllrlrrrrllrlll case22rlllrrrllrlrrrrllrllr

theorem case22rlllrrrllrlrrrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) 19 10449) :=
  EmptyBox.join 3 21615 case22rlllrrrllrlrrrrllrll case22rlllrrrllrlrrrrllrlr

theorem case22rlllrrrllrlrrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 2 11838) :=
  EmptyBox.join 19 10449 case22rlllrrrllrlrrrrllrl case22rlllrrrllrlrrrrllrr

theorem case22rlllrrrllrlrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) :=
  EmptyBox.join 2 11838 case22rlllrrrllrlrrrrlll case22rlllrrrllrlrrrrllr

theorem case22rlllrrrllrlrrrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 3 23171) 1 24440) 20 13432) :=
  EmptyBox.join 4 24774 case22rlllrrrllrlrrrrlrlllll case22rlllrrrllrlrrrrlrllllr

theorem case22rlllrrrllrlrrrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 3 23171) 1 24440) :=
  EmptyBox.join 20 13432 case22rlllrrrllrlrrrrlrllll case22rlllrrrllrlrrrrlrlllr

theorem case22rlllrrrllrlrrrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 3 23171) :=
  EmptyBox.join 1 24440 case22rlllrrrllrlrrrrlrlll case22rlllrrrllrlrrrrlrllr

theorem case22rlllrrrllrlrrrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) :=
  EmptyBox.join 3 23171 case22rlllrrrllrlrrrrlrll case22rlllrrrllrlrrrrlrlr

theorem case22rlllrrrllrlrrrrlrrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) 1 24178) 20 13217) 3 22612) 4 24772) 19 10374) :=
  EmptyBox.join 20 7133 case22rlllrrrllrlrrrrlrrrlllrll case22rlllrrrllrlrrrrlrrrlllrlr

theorem case22rlllrrrllrlrrrrlrrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) 1 24178) 20 13217) 3 22612) 4 24772) :=
  EmptyBox.join 19 10374 case22rlllrrrllrlrrrrlrrrlllrl case22rlllrrrllrlrrrrlrrrlllrr

theorem case22rlllrrrllrlrrrrlrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) 1 24178) 20 13217) 3 22612) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrrrlrrrllll case22rlllrrrllrlrrrrlrrrlllr

theorem case22rlllrrrllrlrrrrlrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) 1 24178) 20 13217) :=
  EmptyBox.join 3 22612 case22rlllrrrllrlrrrrlrrrlll case22rlllrrrllrlrrrrlrrrllr

theorem case22rlllrrrllrlrrrrlrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) 1 24178) :=
  EmptyBox.join 20 13217 case22rlllrrrllrlrrrrlrrrll case22rlllrrrllrlrrrrlrrrlr

theorem case22rlllrrrllrlrrrrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) 2 11673) :=
  EmptyBox.join 1 24178 case22rlllrrrllrlrrrrlrrrl case22rlllrrrllrlrrrrlrrrr

theorem case22rlllrrrllrlrrrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) 5 30060) :=
  EmptyBox.join 2 11673 case22rlllrrrllrlrrrrlrrl case22rlllrrrllrlrrrrlrrr

theorem case22rlllrrrllrlrrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24311) :=
  EmptyBox.join 5 30060 case22rlllrrrllrlrrrrlrl case22rlllrrrllrlrrrrlrr

theorem case22rlllrrrllrlrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) :=
  EmptyBox.join 29 24311 case22rlllrrrllrlrrrrll case22rlllrrrllrlrrrrlr

theorem case22rlllrrrllrlrrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) 19 11662) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrrrrlll case22rlllrrrllrlrrrrrllr

theorem case22rlllrrrllrlrrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) :=
  EmptyBox.join 19 11662 case22rlllrrrllrlrrrrrll case22rlllrrrllrlrrrrrlr

theorem case22rlllrrrllrlrrrrrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) 2 11879) 3 21441) 1 24729) 20 8699) :=
  EmptyBox.join 4 24772 case22rlllrrrllrlrrrrrrrllrl case22rlllrrrllrlrrrrrrrllrr

theorem case22rlllrrrllrlrrrrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) 2 11879) 3 21441) 1 24729) :=
  EmptyBox.join 20 8699 case22rlllrrrllrlrrrrrrrlll case22rlllrrrllrlrrrrrrrllr

theorem case22rlllrrrllrlrrrrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) 2 11879) 3 21441) :=
  EmptyBox.join 1 24729 case22rlllrrrllrlrrrrrrrll case22rlllrrrllrlrrrrrrrlr

theorem case22rlllrrrllrlrrrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) 2 11879) :=
  EmptyBox.join 3 21441 case22rlllrrrllrlrrrrrrrl case22rlllrrrllrlrrrrrrrr

theorem case22rlllrrrllrlrrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) 29 24550) :=
  EmptyBox.join 2 11879 case22rlllrrrllrlrrrrrrl case22rlllrrrllrlrrrrrrr

theorem case22rlllrrrllrlrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) 5 31054) :=
  EmptyBox.join 29 24550 case22rlllrrrllrlrrrrrl case22rlllrrrllrlrrrrrr

theorem case22rlllrrrllrlrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) 4 23773) :=
  EmptyBox.join 5 31054 case22rlllrrrllrlrrrrl case22rlllrrrllrlrrrrr

theorem case22rlllrrrllrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) 29 22389) :=
  EmptyBox.join 4 23773 case22rlllrrrllrlrrrl case22rlllrrrllrlrrrr

theorem case22rlllrrrllrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) 29 16070) :=
  EmptyBox.join 29 22389 case22rlllrrrllrlrrl case22rlllrrrllrlrrr

theorem case22rlllrrrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) 5 28687) :=
  EmptyBox.join 29 16070 case22rlllrrrllrlrl case22rlllrrrllrlrr

theorem case22rlllrrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) 28 77967) :=
  EmptyBox.join 5 28687 case22rlllrrrllrll case22rlllrrrllrlr

theorem case22rlllrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 4 22050) :=
  EmptyBox.join 28 77967 case22rlllrrrllrl case22rlllrrrllrr

theorem case22rlllrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) :=
  EmptyBox.join 4 22050 case22rlllrrrlll case22rlllrrrllr

theorem case22rlllrrrlrlllllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 28 80349) 3 21671) 2 13494) 1 25475) 4 20290) :=
  EmptyBox.join 5 24514 case22rlllrrrlrlllllllrlrl case22rlllrrrlrlllllllrlrr

theorem case22rlllrrrlrlllllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 28 80349) 3 21671) 2 13494) 1 25475) :=
  EmptyBox.join 4 20290 case22rlllrrrlrlllllllrll case22rlllrrrlrlllllllrlr

theorem case22rlllrrrlrlllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 28 80349) 3 21671) 2 13494) :=
  EmptyBox.join 1 25475 case22rlllrrrlrlllllllrl case22rlllrrrlrlllllllrr

theorem case22rlllrrrlrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 28 80349) 3 21671) :=
  EmptyBox.join 2 13494 case22rlllrrrlrllllllll case22rlllrrrlrlllllllr

theorem case22rlllrrrlrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 28 80349) :=
  EmptyBox.join 3 21671 case22rlllrrrlrlllllll case22rlllrrrlrllllllr

theorem case22rlllrrrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) :=
  EmptyBox.join 28 80349 case22rlllrrrlrllllll case22rlllrrrlrlllllr

theorem case22rlllrrrlrllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 20 14264) 1 25154) 28 75183) :=
  EmptyBox.join 4 20486 case22rlllrrrlrllllrllll case22rlllrrrlrllllrlllr

theorem case22rlllrrrlrllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 20 14264) 1 25154) :=
  EmptyBox.join 28 75183 case22rlllrrrlrllllrlll case22rlllrrrlrllllrllr

theorem case22rlllrrrlrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) 20 14264) :=
  EmptyBox.join 1 25154 case22rlllrrrlrllllrll case22rlllrrrlrllllrlr

theorem case22rlllrrrlrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 5 26320) :=
  EmptyBox.join 20 14264 case22rlllrrrlrllllrl case22rlllrrrlrllllrr

theorem case22rlllrrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) :=
  EmptyBox.join 5 26320 case22rlllrrrlrlllll case22rlllrrrlrllllr

theorem case22rlllrrrlrlllrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) 1 25887) 3 23238) 20 6747) 28 80084) :=
  EmptyBox.join 5 24623 case22rlllrrrlrlllrlllllll case22rlllrrrlrlllrllllllr

theorem case22rlllrrrlrlllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) 1 25887) 3 23238) 20 6747) :=
  EmptyBox.join 28 80084 case22rlllrrrlrlllrllllll case22rlllrrrlrlllrlllllr

theorem case22rlllrrrlrlllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) 1 25887) 3 23238) :=
  EmptyBox.join 20 6747 case22rlllrrrlrlllrlllll case22rlllrrrlrlllrllllr

theorem case22rlllrrrlrlllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) 1 25887) :=
  EmptyBox.join 3 23238 case22rlllrrrlrlllrllll case22rlllrrrlrlllrlllr

theorem case22rlllrrrlrlllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) :=
  EmptyBox.join 1 25887 case22rlllrrrlrlllrlll case22rlllrrrlrlllrllr

theorem case22rlllrrrlrlllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) 3 21394) :=
  EmptyBox.join 1 23930 case22rlllrrrlrlllrlrll case22rlllrrrlrlllrlrlr

theorem case22rlllrrrlrlllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) 5 26320) :=
  EmptyBox.join 3 21394 case22rlllrrrlrlllrlrl case22rlllrrrlrlllrlrr

theorem case22rlllrrrlrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) 20 14350) :=
  EmptyBox.join 5 26320 case22rlllrrrlrlllrll case22rlllrrrlrlllrlr

theorem case22rlllrrrlrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 29 30815) :=
  EmptyBox.join 20 14350 case22rlllrrrlrlllrl case22rlllrrrlrlllrr

theorem case22rlllrrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) :=
  EmptyBox.join 29 30815 case22rlllrrrlrllll case22rlllrrrlrlllr

theorem case22rlllrrrlrllrllllllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) 29 31113) 2 11510) 4 23782) 3 17970) :=
  EmptyBox.join 2 12238 case22rlllrrrlrllrllllllrrll case22rlllrrrlrllrllllllrrlr

theorem case22rlllrrrlrllrllllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) 29 31113) 2 11510) 4 23782) :=
  EmptyBox.join 3 17970 case22rlllrrrlrllrllllllrrl case22rlllrrrlrllrllllllrrr

theorem case22rlllrrrlrllrllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) 29 31113) 2 11510) :=
  EmptyBox.join 4 23782 case22rlllrrrlrllrllllllrl case22rlllrrrlrllrllllllrr

theorem case22rlllrrrlrllrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) 29 31113) :=
  EmptyBox.join 2 11510 case22rlllrrrlrllrlllllll case22rlllrrrlrllrllllllr

theorem case22rlllrrrlrllrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) 29 31113) :=
  EmptyBox.join 1 23377 case22rlllrrrlrllrlllllrl case22rlllrrrlrllrlllllrr

theorem case22rlllrrrlrllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) 3 19119) :=
  EmptyBox.join 29 31113 case22rlllrrrlrllrllllll case22rlllrrrlrllrlllllr

theorem case22rlllrrrlrllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 20 13397) :=
  EmptyBox.join 3 19119 case22rlllrrrlrllrlllll case22rlllrrrlrllrllllr

theorem case22rlllrrrlrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) :=
  EmptyBox.join 20 13397 case22rlllrrrlrllrllll case22rlllrrrlrllrlllr

theorem case22rlllrrrlrllrllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) 28 72489) 1 25713) 4 23782) 20 11332) :=
  EmptyBox.join 2 14537 case22rlllrrrlrllrllrllllll case22rlllrrrlrllrllrlllllr

theorem case22rlllrrrlrllrllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) 28 72489) 1 25713) 4 23782) :=
  EmptyBox.join 20 11332 case22rlllrrrlrllrllrlllll case22rlllrrrlrllrllrllllr

theorem case22rlllrrrlrllrllrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) 28 72489) 1 25713) 4 23782) :=
  EmptyBox.join 2 14537 case22rlllrrrlrllrllrlllrl case22rlllrrrlrllrllrlllrr

theorem case22rlllrrrlrllrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) 28 72489) 1 25713) :=
  EmptyBox.join 4 23782 case22rlllrrrlrllrllrllll case22rlllrrrlrllrllrlllr

theorem case22rlllrrrlrllrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) 28 72489) :=
  EmptyBox.join 1 25713 case22rlllrrrlrllrllrlll case22rlllrrrlrllrllrllr

theorem case22rlllrrrlrllrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) 19 13552) :=
  EmptyBox.join 28 72489 case22rlllrrrlrllrllrll case22rlllrrrlrllrllrlr

theorem case22rlllrrrlrllrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) 2 13200) :=
  EmptyBox.join 19 13552 case22rlllrrrlrllrllrl case22rlllrrrlrllrllrr

theorem case22rlllrrrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 3 22897) :=
  EmptyBox.join 2 13200 case22rlllrrrlrllrlll case22rlllrrrlrllrllr

theorem case22rlllrrrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) :=
  EmptyBox.join 3 22897 case22rlllrrrlrllrll case22rlllrrrlrllrlr

theorem case22rlllrrrlrllrrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) 28 74317) :=
  EmptyBox.join 5 27641 case22rlllrrrlrllrrllllllll case22rlllrrrlrllrrlllllllr

theorem case22rlllrrrlrllrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) :=
  EmptyBox.join 28 74317 case22rlllrrrlrllrrlllllll case22rlllrrrlrllrrllllllr

theorem case22rlllrrrlrllrrlllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) 28 75748) 2 13494) 19 10781) :=
  EmptyBox.join 5 27405 case22rlllrrrlrllrrlllllrlrll case22rlllrrrlrllrrlllllrlrlr

theorem case22rlllrrrlrllrrlllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) 28 75748) 2 13494) :=
  EmptyBox.join 19 10781 case22rlllrrrlrllrrlllllrlrl case22rlllrrrlrllrrlllllrlrr

theorem case22rlllrrrlrllrrlllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) 28 75748) :=
  EmptyBox.join 2 13494 case22rlllrrrlrllrrlllllrll case22rlllrrrlrllrrlllllrlr

theorem case22rlllrrrlrllrrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) 29 28582) :=
  EmptyBox.join 28 75748 case22rlllrrrlrllrrlllllrl case22rlllrrrlrllrrlllllrr

theorem case22rlllrrrlrllrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) 3 22739) :=
  EmptyBox.join 29 28582 case22rlllrrrlrllrrllllll case22rlllrrrlrllrrlllllr

theorem case22rlllrrrlrllrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) 1 24945) :=
  EmptyBox.join 3 22739 case22rlllrrrlrllrrlllll case22rlllrrrlrllrrllllr

theorem case22rlllrrrlrllrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 20 14132) :=
  EmptyBox.join 1 24945 case22rlllrrrlrllrrllll case22rlllrrrlrllrrlllr

theorem case22rlllrrrlrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) :=
  EmptyBox.join 20 14132 case22rlllrrrlrllrrlll case22rlllrrrlrllrrllr

theorem case22rlllrrrlrllrrlrrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) 1 25584) 2 14684) 20 11846) 3 19766) :=
  EmptyBox.join 3 18346 case22rlllrrrlrllrrlrrllllllll case22rlllrrrlrllrrlrrlllllllr

theorem case22rlllrrrlrllrrlrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) 1 25584) 2 14684) 20 11846) :=
  EmptyBox.join 3 19766 case22rlllrrrlrllrrlrrlllllll case22rlllrrrlrllrrlrrllllllr

theorem case22rlllrrrlrllrrlrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) 1 25584) 2 14684) :=
  EmptyBox.join 20 11846 case22rlllrrrlrllrrlrrllllll case22rlllrrrlrllrrlrrlllllr

theorem case22rlllrrrlrllrrlrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) 1 25584) 2 14684) :=
  EmptyBox.join 20 11124 case22rlllrrrlrllrrlrrllllrl case22rlllrrrlrllrrlrrllllrr

theorem case22rlllrrrlrllrrlrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) 1 25584) :=
  EmptyBox.join 2 14684 case22rlllrrrlrllrrlrrlllll case22rlllrrrlrllrrlrrllllr

theorem case22rlllrrrlrllrrlrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) 19 12201) :=
  EmptyBox.join 1 25584 case22rlllrrrlrllrrlrrllll case22rlllrrrlrllrrlrrlllr

theorem case22rlllrrrlrllrrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) 28 68244) :=
  EmptyBox.join 19 12201 case22rlllrrrlrllrrlrrlll case22rlllrrrlrllrrlrrllr

theorem case22rlllrrrlrllrrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) 3 22871) :=
  EmptyBox.join 28 68244 case22rlllrrrlrllrrlrrll case22rlllrrrlrllrrlrrlr

theorem case22rlllrrrlrllrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) 2 13416) :=
  EmptyBox.join 3 22871 case22rlllrrrlrllrrlrrl case22rlllrrrlrllrrlrrr

theorem case22rlllrrrlrllrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 4 23782) :=
  EmptyBox.join 2 13416 case22rlllrrrlrllrrlrl case22rlllrrrlrllrrlrr

theorem case22rlllrrrlrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) :=
  EmptyBox.join 4 23782 case22rlllrrrlrllrrll case22rlllrrrlrllrrlr

theorem case22rlllrrrlrllrrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 3 20468) 2 13494) 20 13069) 1 24964) 4 23782) :=
  EmptyBox.join 2 14708 case22rlllrrrlrllrrrlrllrl case22rlllrrrlrllrrrlrllrr

theorem case22rlllrrrlrllrrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 3 20468) 2 13494) 20 13069) 1 24964) :=
  EmptyBox.join 4 23782 case22rlllrrrlrllrrrlrlll case22rlllrrrlrllrrrlrllr

theorem case22rlllrrrlrllrrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 3 20468) 2 13494) 20 13069) :=
  EmptyBox.join 1 24964 case22rlllrrrlrllrrrlrll case22rlllrrrlrllrrrlrlr

theorem case22rlllrrrlrllrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 3 20468) 2 13494) :=
  EmptyBox.join 20 13069 case22rlllrrrlrllrrrlrl case22rlllrrrlrllrrrlrr

theorem case22rlllrrrlrllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) 3 20468) :=
  EmptyBox.join 2 13494 case22rlllrrrlrllrrrll case22rlllrrrlrllrrrlr

theorem case22rlllrrrlrllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) 29 30815) :=
  EmptyBox.join 3 20468 case22rlllrrrlrllrrrl case22rlllrrrlrllrrrr

theorem case22rlllrrrlrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) 5 26302) :=
  EmptyBox.join 29 30815 case22rlllrrrlrllrrl case22rlllrrrlrllrrr

theorem case22rlllrrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22065) :=
  EmptyBox.join 5 26302 case22rlllrrrlrllrl case22rlllrrrlrllrr

theorem case22rlllrrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) :=
  EmptyBox.join 4 22065 case22rlllrrrlrlll case22rlllrrrlrllr

theorem case22rlllrrrlrlrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31439) 3 22023) 2 11756) :=
  EmptyBox.join 1 23989 case22rlllrrrlrlrlllrl case22rlllrrrlrlrlllrr

theorem case22rlllrrrlrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31439) 3 22023) :=
  EmptyBox.join 2 11756 case22rlllrrrlrlrllll case22rlllrrrlrlrlllr

theorem case22rlllrrrlrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31439) :=
  EmptyBox.join 3 22023 case22rlllrrrlrlrlll case22rlllrrrlrlrllr

theorem case22rlllrrrlrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) :=
  EmptyBox.join 29 31439 case22rlllrrrlrlrll case22rlllrrrlrlrlr

theorem case22rlllrrrlrlrrlllrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) 1 25887) 20 14312) 28 73152) 3 21230) 19 12523) :=
  EmptyBox.join 5 29728 case22rlllrrrlrlrrlllrlllllll case22rlllrrrlrlrrlllrllllllr

theorem case22rlllrrrlrlrrlllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) 1 25887) 20 14312) 28 73152) 3 21230) :=
  EmptyBox.join 19 12523 case22rlllrrrlrlrrlllrllllll case22rlllrrrlrlrrlllrlllllr

theorem case22rlllrrrlrlrrlllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) 1 25887) 20 14312) 28 73152) :=
  EmptyBox.join 3 21230 case22rlllrrrlrlrrlllrlllll case22rlllrrrlrlrrlllrllllr

theorem case22rlllrrrlrlrrlllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) 1 25887) 20 14312) :=
  EmptyBox.join 28 73152 case22rlllrrrlrlrrlllrllll case22rlllrrrlrlrrlllrlllr

theorem case22rlllrrrlrlrrlllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) 1 25887) :=
  EmptyBox.join 20 14312 case22rlllrrrlrlrrlllrlll case22rlllrrrlrlrrlllrllr

theorem case22rlllrrrlrlrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) 5 31054) :=
  EmptyBox.join 1 25887 case22rlllrrrlrlrrlllrll case22rlllrrrlrlrrlllrlr

theorem case22rlllrrrlrlrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11545) :=
  EmptyBox.join 5 31054 case22rlllrrrlrlrrlllrl case22rlllrrrlrlrrlllrr

theorem case22rlllrrrlrlrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) :=
  EmptyBox.join 2 11545 case22rlllrrrlrlrrllll case22rlllrrrlrlrrlllr

theorem case22rlllrrrlrlrrllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11499) 3 21469) 1 23493) :=
  EmptyBox.join 5 31045 case22rlllrrrlrlrrllrrlll case22rlllrrrlrlrrllrrllr

theorem case22rlllrrrlrlrrllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11499) 3 21469) :=
  EmptyBox.join 1 23493 case22rlllrrrlrlrrllrrll case22rlllrrrlrlrrllrrlr

theorem case22rlllrrrlrlrrllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) 2 11499) :=
  EmptyBox.join 3 21469 case22rlllrrrlrlrrllrrl case22rlllrrrlrlrrllrrr

theorem case22rlllrrrlrlrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 29 29259) :=
  EmptyBox.join 2 11499 case22rlllrrrlrlrrllrl case22rlllrrrlrlrrllrr

theorem case22rlllrrrlrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) :=
  EmptyBox.join 29 29259 case22rlllrrrlrlrrlll case22rlllrrrlrlrrllr

theorem case22rlllrrrlrlrrlrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 5 31054) 28 73414) 20 8727) 2 12354) :=
  EmptyBox.join 5 29779 case22rlllrrrlrlrrlrlllllrl case22rlllrrrlrlrrlrlllllrr

theorem case22rlllrrrlrlrrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 5 31054) 28 73414) 20 8727) :=
  EmptyBox.join 2 12354 case22rlllrrrlrlrrlrllllll case22rlllrrrlrlrrlrlllllr

theorem case22rlllrrrlrlrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 5 31054) 28 73414) :=
  EmptyBox.join 20 8727 case22rlllrrrlrlrrlrlllll case22rlllrrrlrlrrlrllllr

theorem case22rlllrrrlrlrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 5 31054) :=
  EmptyBox.join 28 73414 case22rlllrrrlrlrrlrllll case22rlllrrrlrlrrlrlllr

theorem case22rlllrrrlrlrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) :=
  EmptyBox.join 5 31054 case22rlllrrrlrlrrlrlll case22rlllrrrlrlrrlrllr

theorem case22rlllrrrlrlrrlrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 2 13494) 28 54598) 19 14337) :=
  EmptyBox.join 1 27784 case22rlllrrrlrlrrlrlrrlll case22rlllrrrlrlrrlrlrrllr

theorem case22rlllrrrlrlrrlrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 2 13494) 28 54598) :=
  EmptyBox.join 19 14337 case22rlllrrrlrlrrlrlrrll case22rlllrrrlrlrrlrlrrlr

theorem case22rlllrrrlrlrrlrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) 2 13494) :=
  EmptyBox.join 28 54598 case22rlllrrrlrlrrlrlrrl case22rlllrrrlrlrrlrlrrr

theorem case22rlllrrrlrlrrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) 1 23723) :=
  EmptyBox.join 2 13494 case22rlllrrrlrlrrlrlrl case22rlllrrrlrlrrlrlrr

theorem case22rlllrrrlrlrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) 3 21244) :=
  EmptyBox.join 1 23723 case22rlllrrrlrlrrlrll case22rlllrrrlrlrrlrlr

theorem case22rlllrrrlrlrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 4 24284) :=
  EmptyBox.join 3 21244 case22rlllrrrlrlrrlrl case22rlllrrrlrlrrlrr

theorem case22rlllrrrlrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) :=
  EmptyBox.join 4 24284 case22rlllrrrlrlrrll case22rlllrrrlrlrrlr

theorem case22rlllrrrlrlrrrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 1 24346) 2 13494) 3 21735) 20 8699) :=
  EmptyBox.join 4 23940 case22rlllrrrlrlrrrrrlrl case22rlllrrrlrlrrrrrlrr

theorem case22rlllrrrlrlrrrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 1 24346) 2 13494) 3 21735) :=
  EmptyBox.join 20 8699 case22rlllrrrlrlrrrrrll case22rlllrrrlrlrrrrrlr

theorem case22rlllrrrlrlrrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 1 24346) 2 13494) :=
  EmptyBox.join 3 21735 case22rlllrrrlrlrrrrrl case22rlllrrrlrlrrrrrr

theorem case22rlllrrrlrlrrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) 1 24346) :=
  EmptyBox.join 2 13494 case22rlllrrrlrlrrrrl case22rlllrrrlrlrrrrr

theorem case22rlllrrrlrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) 29 31334) :=
  EmptyBox.join 1 24346 case22rlllrrrlrlrrrl case22rlllrrrlrlrrrr

theorem case22rlllrrrlrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 4 22338) :=
  EmptyBox.join 29 31334 case22rlllrrrlrlrrl case22rlllrrrlrlrrr

theorem case22rlllrrrlrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) :=
  EmptyBox.join 4 22338 case22rlllrrrlrlrl case22rlllrrrlrlrr

theorem case22rlllrrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) :=
  EmptyBox.join 5 28687 case22rlllrrrlrll case22rlllrrrlrlr

theorem case22rlllrrrlrrlllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 1 23925) 5 26320) 2 13494) :=
  EmptyBox.join 3 21364 case22rlllrrrlrrlllrlrl case22rlllrrrlrrlllrlrr

theorem case22rlllrrrlrrlllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 1 23925) 5 26320) :=
  EmptyBox.join 2 13494 case22rlllrrrlrrlllrll case22rlllrrrlrrlllrlr

theorem case22rlllrrrlrrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 1 23925) :=
  EmptyBox.join 5 26320 case22rlllrrrlrrlllrl case22rlllrrrlrrlllrr

theorem case22rlllrrrlrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) :=
  EmptyBox.join 1 23925 case22rlllrrrlrrllll case22rlllrrrlrrlllr

theorem case22rlllrrrlrrllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 3 23036) 1 25887) 20 14270) 5 26320) :=
  EmptyBox.join 2 13494 case22rlllrrrlrrllrlllll case22rlllrrrlrrllrllllr

theorem case22rlllrrrlrrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 3 23036) 1 25887) 20 14270) :=
  EmptyBox.join 5 26320 case22rlllrrrlrrllrllll case22rlllrrrlrrllrlllr

theorem case22rlllrrrlrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 3 23036) 1 25887) :=
  EmptyBox.join 20 14270 case22rlllrrrlrrllrlll case22rlllrrrlrrllrllr

theorem case22rlllrrrlrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) 3 23036) :=
  EmptyBox.join 1 25887 case22rlllrrrlrrllrll case22rlllrrrlrrllrlr

theorem case22rlllrrrlrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) 4 23150) :=
  EmptyBox.join 3 23036 case22rlllrrrlrrllrl case22rlllrrrlrrllrr

theorem case22rlllrrrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) :=
  EmptyBox.join 4 23150 case22rlllrrrlrrlll case22rlllrrrlrrllr

theorem case22rlllrrrlrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41448) :=
  EmptyBox.join 4 23150 case22rlllrrrlrrlrl case22rlllrrrlrrlrr

theorem case22rlllrrrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) :=
  EmptyBox.join 29 41448 case22rlllrrrlrrll case22rlllrrrlrrlr

theorem case22rlllrrrlrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41731) 4 23150) :=
  EmptyBox.join 1 24453 case22rlllrrrlrrrlrl case22rlllrrrlrrrlrr

theorem case22rlllrrrlrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) 29 41731) :=
  EmptyBox.join 4 23150 case22rlllrrrlrrrll case22rlllrrrlrrrlr

theorem case22rlllrrrlrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) 5 28687) :=
  EmptyBox.join 29 41731 case22rlllrrrlrrrl case22rlllrrrlrrrr

theorem case22rlllrrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) 29 36132) :=
  EmptyBox.join 5 28687 case22rlllrrrlrrl case22rlllrrrlrrr

theorem case22rlllrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 29 26965) :=
  EmptyBox.join 29 36132 case22rlllrrrlrl case22rlllrrrlrr

theorem case22rlllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) :=
  EmptyBox.join 29 26965 case22rlllrrrll case22rlllrrrlr

theorem case22rlllrrrrllllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 12455) 3 20100) :=
  EmptyBox.join 2 11479 case22rlllrrrrlllllllll case22rlllrrrrllllllllr

theorem case22rlllrrrrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 12455) :=
  EmptyBox.join 3 20100 case22rlllrrrrllllllll case22rlllrrrrlllllllr

theorem case22rlllrrrrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) :=
  EmptyBox.join 20 12455 case22rlllrrrrlllllll case22rlllrrrrllllllr

theorem case22rlllrrrrlllllrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27238) 3 19737) 2 14442) :=
  EmptyBox.join 2 13626 case22rlllrrrrlllllrllllll case22rlllrrrrlllllrlllllr

theorem case22rlllrrrrlllllrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27238) 3 19737) :=
  EmptyBox.join 2 14442 case22rlllrrrrlllllrlllll case22rlllrrrrlllllrllllr

theorem case22rlllrrrrlllllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27238) :=
  EmptyBox.join 3 19737 case22rlllrrrrlllllrllll case22rlllrrrrlllllrlllr

theorem case22rlllrrrrlllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) :=
  EmptyBox.join 1 27238 case22rlllrrrrlllllrlll case22rlllrrrrlllllrllr

theorem case22rlllrrrrlllllrlrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) 2 14442) 3 21167) 3 19030) 3 17919) 2 13626) :=
  EmptyBox.join 4 27319 case22rlllrrrrlllllrlrlllllrl case22rlllrrrrlllllrlrlllllrr

theorem case22rlllrrrrlllllrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) 2 14442) 3 21167) 3 19030) 3 17919) :=
  EmptyBox.join 2 13626 case22rlllrrrrlllllrlrllllll case22rlllrrrrlllllrlrlllllr

theorem case22rlllrrrrlllllrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) 2 14442) 3 21167) 3 19030) :=
  EmptyBox.join 3 17919 case22rlllrrrrlllllrlrlllll case22rlllrrrrlllllrlrllllr

theorem case22rlllrrrrlllllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) 2 14442) 3 21167) :=
  EmptyBox.join 3 19030 case22rlllrrrrlllllrlrllll case22rlllrrrrlllllrlrlllr

theorem case22rlllrrrrlllllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) 2 14442) :=
  EmptyBox.join 3 21167 case22rlllrrrrlllllrlrlll case22rlllrrrrlllllrlrllr

theorem case22rlllrrrrlllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) 1 27727) :=
  EmptyBox.join 2 14442 case22rlllrrrrlllllrlrll case22rlllrrrrlllllrlrlr

theorem case22rlllrrrrlllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) 5 26229) :=
  EmptyBox.join 1 27727 case22rlllrrrrlllllrlrl case22rlllrrrrlllllrlrr

theorem case22rlllrrrrlllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) 20 11040) :=
  EmptyBox.join 5 26229 case22rlllrrrrlllllrll case22rlllrrrrlllllrlr

theorem case22rlllrrrrlllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 2 13035) :=
  EmptyBox.join 20 11040 case22rlllrrrrlllllrl case22rlllrrrrlllllrr

theorem case22rlllrrrrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) :=
  EmptyBox.join 2 13035 case22rlllrrrrllllll case22rlllrrrrlllllr

theorem case22rlllrrrrllllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 3 20871) 2 12653) 20 10315) 2 14220) 1 25870) :=
  EmptyBox.join 4 30543 case22rlllrrrrllllrlrllll case22rlllrrrrllllrlrlllr

theorem case22rlllrrrrllllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 3 20871) 2 12653) 20 10315) 2 14220) :=
  EmptyBox.join 1 25870 case22rlllrrrrllllrlrlll case22rlllrrrrllllrlrllr

theorem case22rlllrrrrllllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 3 20871) 2 12653) 20 10315) :=
  EmptyBox.join 2 14220 case22rlllrrrrllllrlrll case22rlllrrrrllllrlrlr

theorem case22rlllrrrrllllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 3 20871) 2 12653) :=
  EmptyBox.join 20 10315 case22rlllrrrrllllrlrl case22rlllrrrrllllrlrr

theorem case22rlllrrrrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) 3 20871) :=
  EmptyBox.join 2 12653 case22rlllrrrrllllrll case22rlllrrrrllllrlr

theorem case22rlllrrrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) 4 28931) :=
  EmptyBox.join 3 20871 case22rlllrrrrllllrl case22rlllrrrrllllrr

theorem case22rlllrrrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 28 74739) :=
  EmptyBox.join 4 28931 case22rlllrrrrlllll case22rlllrrrrllllr

theorem case22rlllrrrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) :=
  EmptyBox.join 28 74739 case22rlllrrrrllll case22rlllrrrrlllr

theorem case22rlllrrrrllrlrllllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11590) 4 27319) :=
  EmptyBox.join 1 26876 case22rlllrrrrllrlrllllrrl case22rlllrrrrllrlrllllrrr

theorem case22rlllrrrrllrlrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11590) :=
  EmptyBox.join 4 27319 case22rlllrrrrllrlrllllrl case22rlllrrrrllrlrllllrr

theorem case22rlllrrrrllrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) :=
  EmptyBox.join 2 11590 case22rlllrrrrllrlrlllll case22rlllrrrrllrlrllllr

theorem case22rlllrrrrllrlrlllrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27863) 2 14418) 3 20357) :=
  EmptyBox.join 5 31736 case22rlllrrrrllrlrlllrrllrll case22rlllrrrrllrlrlllrrllrlr

theorem case22rlllrrrrllrlrlllrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27863) 2 14418) :=
  EmptyBox.join 3 20357 case22rlllrrrrllrlrlllrrllrl case22rlllrrrrllrlrlllrrllrr

theorem case22rlllrrrrllrlrlllrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27863) :=
  EmptyBox.join 2 14418 case22rlllrrrrllrlrlllrrlll case22rlllrrrrllrlrlllrrllr

theorem case22rlllrrrrllrlrlllrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) :=
  EmptyBox.join 1 27863 case22rlllrrrrllrlrlllrrll case22rlllrrrrllrlrlllrrlr

theorem case22rlllrrrrllrlrlllrrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27059) 2 14364) 3 19951) 19 6869) :=
  EmptyBox.join 2 15212 case22rlllrrrrllrlrlllrrrlrlll case22rlllrrrrllrlrlllrrrlrllr

theorem case22rlllrrrrllrlrlllrrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27059) 2 14364) 3 19951) :=
  EmptyBox.join 19 6869 case22rlllrrrrllrlrlllrrrlrll case22rlllrrrrllrlrlllrrrlrlr

theorem case22rlllrrrrllrlrlllrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27059) 2 14364) :=
  EmptyBox.join 3 19951 case22rlllrrrrllrlrlllrrrlrl case22rlllrrrrllrlrlllrrrlrr

theorem case22rlllrrrrllrlrlllrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) 1 27059) :=
  EmptyBox.join 2 14364 case22rlllrrrrllrlrlllrrrll case22rlllrrrrllrlrlllrrrlr

theorem case22rlllrrrrllrlrlllrrr : EmptyBox (config 16 22) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) 4 27319) :=
  EmptyBox.join 1 27059 case22rlllrrrrllrlrlllrrrl case22rlllrrrrllrlrlllrrrr

theorem case22rlllrrrrllrlrlllrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) 2 11704) :=
  EmptyBox.join 4 27319 case22rlllrrrrllrlrlllrrl case22rlllrrrrllrlrlllrrr

theorem case22rlllrrrrllrlrlllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) 5 30988) :=
  EmptyBox.join 2 11704 case22rlllrrrrllrlrlllrl case22rlllrrrrllrlrlllrr

theorem case22rlllrrrrllrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) 19 10967) :=
  EmptyBox.join 5 30988 case22rlllrrrrllrlrllll case22rlllrrrrllrlrlllr

theorem case22rlllrrrrllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 28 70032) :=
  EmptyBox.join 19 10967 case22rlllrrrrllrlrlll case22rlllrrrrllrlrllr

theorem case22rlllrrrrllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) :=
  EmptyBox.join 28 70032 case22rlllrrrrllrlrll case22rlllrrrrllrlrlr

theorem case22rlllrrrrllrlrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 2 10720) 3 19261) 20 14040) :=
  EmptyBox.join 3 18053 case22rlllrrrrllrlrrllrlll case22rlllrrrrllrlrrllrllr

theorem case22rlllrrrrllrlrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 2 10720) 3 19261) :=
  EmptyBox.join 20 14040 case22rlllrrrrllrlrrllrll case22rlllrrrrllrlrrllrlr

theorem case22rlllrrrrllrlrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 2 10720) :=
  EmptyBox.join 3 19261 case22rlllrrrrllrlrrllrl case22rlllrrrrllrlrrllrr

theorem case22rlllrrrrllrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) :=
  EmptyBox.join 2 10720 case22rlllrrrrllrlrrlll case22rlllrrrrllrlrrllr

theorem case22rlllrrrrllrlrrlrllllllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) 3 19963) 20 12228) 3 18460) 3 17588) 2 14010) :=
  EmptyBox.join 4 27319 case22rlllrrrrllrlrrlrllllllllrl case22rlllrrrrllrlrrlrllllllllrr

theorem case22rlllrrrrllrlrrlrllllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) 3 19963) 20 12228) 3 18460) 3 17588) :=
  EmptyBox.join 2 14010 case22rlllrrrrllrlrrlrlllllllll case22rlllrrrrllrlrrlrllllllllr

theorem case22rlllrrrrllrlrrlrlllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) 3 19963) 20 12228) 3 18460) :=
  EmptyBox.join 3 17588 case22rlllrrrrllrlrrlrllllllll case22rlllrrrrllrlrrlrlllllllr

theorem case22rlllrrrrllrlrrlrllllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) 3 19963) 20 12228) :=
  EmptyBox.join 3 18460 case22rlllrrrrllrlrrlrlllllll case22rlllrrrrllrlrrlrllllllr

theorem case22rlllrrrrllrlrrlrlllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) 3 19963) :=
  EmptyBox.join 20 12228 case22rlllrrrrllrlrrlrllllll case22rlllrrrrllrlrrlrlllllr

theorem case22rlllrrrrllrlrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 1 27259) :=
  EmptyBox.join 3 19963 case22rlllrrrrllrlrrlrlllll case22rlllrrrrllrlrrlrllllr

theorem case22rlllrrrrllrlrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) :=
  EmptyBox.join 1 27259 case22rlllrrrrllrlrrlrllll case22rlllrrrrllrlrrlrlllr

theorem case22rlllrrrrllrlrrlrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 20 12524) 3 19283) 1 26435) :=
  EmptyBox.join 4 27319 case22rlllrrrrllrlrrlrllrllll case22rlllrrrrllrlrrlrllrlllr

theorem case22rlllrrrrllrlrrlrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 20 12524) 3 19283) :=
  EmptyBox.join 1 26435 case22rlllrrrrllrlrrlrllrlll case22rlllrrrrllrlrrlrllrllr

theorem case22rlllrrrrllrlrrlrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) 20 12524) :=
  EmptyBox.join 3 19283 case22rlllrrrrllrlrrlrllrll case22rlllrrrrllrlrrlrllrlr

theorem case22rlllrrrrllrlrrlrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) 2 14722) :=
  EmptyBox.join 20 12524 case22rlllrrrrllrlrrlrllrl case22rlllrrrrllrlrrlrllrr

theorem case22rlllrrrrllrlrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) 19 11911) :=
  EmptyBox.join 2 14722 case22rlllrrrrllrlrrlrlll case22rlllrrrrllrlrrlrllr

theorem case22rlllrrrrllrlrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) 28 66421) :=
  EmptyBox.join 19 11911 case22rlllrrrrllrlrrlrll case22rlllrrrrllrlrrlrlr

theorem case22rlllrrrrllrlrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 2 13494) :=
  EmptyBox.join 28 66421 case22rlllrrrrllrlrrlrl case22rlllrrrrllrlrrlrr

theorem case22rlllrrrrllrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) :=
  EmptyBox.join 2 13494 case22rlllrrrrllrlrrll case22rlllrrrrllrlrrlr

theorem case22rlllrrrrllrlrrrlrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24711) 20 14088) 28 67948) 5 31896) 19 11070) :=
  EmptyBox.join 28 32102 case22rlllrrrrllrlrrrlrllllrll case22rlllrrrrllrlrrrlrllllrlr

theorem case22rlllrrrrllrlrrrlrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24711) 20 14088) 28 67948) 5 31896) :=
  EmptyBox.join 19 11070 case22rlllrrrrllrlrrrlrllllrl case22rlllrrrrllrlrrrlrllllrr

theorem case22rlllrrrrllrlrrrlrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24711) 20 14088) 28 67948) :=
  EmptyBox.join 5 31896 case22rlllrrrrllrlrrrlrlllll case22rlllrrrrllrlrrrlrllllr

theorem case22rlllrrrrllrlrrrlrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24711) 20 14088) :=
  EmptyBox.join 28 67948 case22rlllrrrrllrlrrrlrllll case22rlllrrrrllrlrrrlrlllr

theorem case22rlllrrrrllrlrrrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24711) :=
  EmptyBox.join 20 14088 case22rlllrrrrllrlrrrlrlll case22rlllrrrrllrlrrrlrllr

theorem case22rlllrrrrllrlrrrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) :=
  EmptyBox.join 1 24711 case22rlllrrrrllrlrrrlrll case22rlllrrrrllrlrrrlrlr

theorem case22rlllrrrrllrlrrrlrrllllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67903) 2 14060) 19 8837) 3 19698) :=
  EmptyBox.join 2 15036 case22rlllrrrrllrlrrrlrrllllrlll case22rlllrrrrllrlrrrlrrllllrllr

theorem case22rlllrrrrllrlrrrlrrllllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67903) 2 14060) 19 8837) :=
  EmptyBox.join 3 19698 case22rlllrrrrllrlrrrlrrllllrll case22rlllrrrrllrlrrrlrrllllrlr

theorem case22rlllrrrrllrlrrrlrrllllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67903) 2 14060) :=
  EmptyBox.join 19 8837 case22rlllrrrrllrlrrrlrrllllrl case22rlllrrrrllrlrrrlrrllllrr

theorem case22rlllrrrrllrlrrrlrrllll : EmptyBox (config 16 22) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67903) :=
  EmptyBox.join 2 14060 case22rlllrrrrllrlrrrlrrlllll case22rlllrrrrllrlrrrlrrllllr

theorem case22rlllrrrrllrlrrrlrrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) :=
  EmptyBox.join 28 67903 case22rlllrrrrllrlrrrlrrllll case22rlllrrrrllrlrrrlrrlllr

theorem case22rlllrrrrllrlrrrlrrllrlll : EmptyBox (config 16 22) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) 29 24971) 19 10127) :=
  EmptyBox.join 4 27996 case22rlllrrrrllrlrrrlrrllrllll case22rlllrrrrllrlrrrlrrllrlllr

theorem case22rlllrrrrllrlrrrlrrllrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) 29 24971) :=
  EmptyBox.join 19 10127 case22rlllrrrrllrlrrrlrrllrlll case22rlllrrrrllrlrrrlrrllrllr

theorem case22rlllrrrrllrlrrrlrrllrlrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) 29 24971) 19 11226) 4 27996) :=
  EmptyBox.join 28 31783 case22rlllrrrrllrlrrrlrrllrlrlll case22rlllrrrrllrlrrrlrrllrlrllr

theorem case22rlllrrrrllrlrrrlrrllrlrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) 29 24971) 19 11226) :=
  EmptyBox.join 4 27996 case22rlllrrrrllrlrrrlrrllrlrll case22rlllrrrrllrlrrrlrrllrlrlr

theorem case22rlllrrrrllrlrrrlrrllrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) 29 24971) :=
  EmptyBox.join 19 11226 case22rlllrrrrllrlrrrlrrllrlrl case22rlllrrrrllrlrrrlrrllrlrr

theorem case22rlllrrrrllrlrrrlrrllrl : EmptyBox (config 16 22) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) 28 67189) :=
  EmptyBox.join 29 24971 case22rlllrrrrllrlrrrlrrllrll case22rlllrrrrllrlrrrlrrllrlr

theorem case22rlllrrrrllrlrrrlrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) 5 31907) :=
  EmptyBox.join 28 67189 case22rlllrrrrllrlrrrlrrllrl case22rlllrrrrllrlrrrlrrllrr

theorem case22rlllrrrrllrlrrrlrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) 20 14228) :=
  EmptyBox.join 5 31907 case22rlllrrrrllrlrrrlrrlll case22rlllrrrrllrlrrrlrrllr

theorem case22rlllrrrrllrlrrrlrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) 1 24525) :=
  EmptyBox.join 20 14228 case22rlllrrrrllrlrrrlrrll case22rlllrrrrllrlrrrlrrlr

theorem case22rlllrrrrllrlrrrlrr : EmptyBox (config 16 22) (setLo (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) 4 27319) :=
  EmptyBox.join 1 24525 case22rlllrrrrllrlrrrlrrl case22rlllrrrrllrlrrrlrrr

theorem case22rlllrrrrllrlrrrlr : EmptyBox (config 16 22) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 2 11504) :=
  EmptyBox.join 4 27319 case22rlllrrrrllrlrrrlrl case22rlllrrrrllrlrrrlrr

theorem case22rlllrrrrllrlrrrl : EmptyBox (config 16 22) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) :=
  EmptyBox.join 2 11504 case22rlllrrrrllrlrrrll case22rlllrrrrllrlrrrlr

theorem case22rlllrrrrllrlrrrrllr : EmptyBox (config 16 22) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 1 25777) 4 27319) 2 11539) :=
  EmptyBox.join 20 9101 case22rlllrrrrllrlrrrrllrl case22rlllrrrrllrlrrrrllrr

theorem case22rlllrrrrllrlrrrrll : EmptyBox (config 16 22) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (seed (config 16 22)) 4 19005) 20 20005) 29 48790) 3 26107) 2 9503) 5 9632) 5 23051) 4 26152) 3 23234) 29 28728) 5 28531) 4 28931) 29 17092) 29 23841) 5 30988) 29 26081) 1 25777) 4 27319) :=
  EmptyBox.join 2 11539 case22rlllrrrrllrlrrrrlll case22rlllrrrrllrlrrrrllr
