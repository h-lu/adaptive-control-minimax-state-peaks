module

public import PeakReview.Proofs.Atlas.R20.Part0011
public import PeakReview.Proofs.Atlas.R20.Tests0012
public import PeakReview.Proofs.Atlas.R20.Tests0013
public import PeakReview.Proofs.Atlas.R20.Tests0014
public import PeakReview.Proofs.Atlas.R20.Tests0015
public import PeakReview.Proofs.Atlas.R20.Tests0016
public import PeakReview.Proofs.Atlas.R20.Tests0017
public import PeakReview.Proofs.Atlas.R20.Tests0018
public import PeakReview.Proofs.Atlas.R20.Tests0019
public import PeakReview.Proofs.Atlas.R20.Tests0020
public import PeakReview.Proofs.Atlas.R20.Tests0021
public import PeakReview.Proofs.Atlas.R20.Tests0022
public import PeakReview.Proofs.Atlas.R20.Tests0023

/-! Join both sides of each cut and close the original signed cases. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Dual.Directions.Atlas.R20

set_option maxRecDepth 65536
set_option maxHeartbeats 48000000

theorem case09llrllllllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) 29 33140) 29 51767) 29 68476) :=
  EmptyBox.join 4 8532 case09llrllllllrlrrll case09llrllllllrlrrlr

theorem case09llrllllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) 29 33140) 29 51767) :=
  EmptyBox.join 29 68476 case09llrllllllrlrrl case09llrllllllrlrrr

theorem case09llrllllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) 29 33140) :=
  EmptyBox.join 29 51767 case09llrllllllrlrl case09llrllllllrlrr

theorem case09llrllllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) 20 4196) :=
  EmptyBox.join 29 33140 case09llrllllllrll case09llrllllllrlr

theorem case09llrllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) 4 6393) :=
  EmptyBox.join 20 4196 case09llrllllllrl case09llrllllllrr

theorem case09llrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 29 77491) :=
  EmptyBox.join 4 6393 case09llrlllllll case09llrllllllr

theorem case09llrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) :=
  EmptyBox.join 29 77491 case09llrllllll case09llrlllllr

theorem case09llrllllrllrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) 29 59416) :=
  EmptyBox.join 4 8175 case09llrllllrllrlllllrll case09llrllllrllrlllllrlr

theorem case09llrllllrllrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) 29 41608) :=
  EmptyBox.join 29 59416 case09llrllllrllrlllllrl case09llrllllrllrlllllrr

theorem case09llrllllrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 20 4109) :=
  EmptyBox.join 29 41608 case09llrllllrllrllllll case09llrllllrllrlllllr

theorem case09llrllllrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) :=
  EmptyBox.join 20 4109 case09llrllllrllrlllll case09llrllllrllrllllr

theorem case09llrllllrllrlllrrrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) 20 1565) :=
  EmptyBox.join 4 9448 case09llrllllrllrlllrrrllrrrl case09llrllllrllrlllrrrllrrrr

theorem case09llrllllrllrlllrrrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) 2 21467) :=
  EmptyBox.join 20 1565 case09llrllllrllrlllrrrllrrl case09llrllllrllrlllrrrllrrr

theorem case09llrllllrllrlllrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) 3 11473) :=
  EmptyBox.join 2 21467 case09llrllllrllrlllrrrllrl case09llrllllrllrlllrrrllrr

theorem case09llrllllrllrlllrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) 20 4076) :=
  EmptyBox.join 3 11473 case09llrllllrllrlllrrrlll case09llrllllrllrlllrrrllr

theorem case09llrllllrllrlllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) 29 60922) :=
  EmptyBox.join 20 4076 case09llrllllrllrlllrrrll case09llrllllrllrlllrrrlr

theorem case09llrllllrllrlllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) 29 41608) :=
  EmptyBox.join 29 60922 case09llrllllrllrlllrrrl case09llrllllrllrlllrrrr

theorem case09llrllllrllrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) 4 8175) :=
  EmptyBox.join 29 41608 case09llrllllrllrlllrrl case09llrllllrllrlllrrr

theorem case09llrllllrllrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) 2 20022) :=
  EmptyBox.join 4 8175 case09llrllllrllrlllrl case09llrllllrllrlllrr

theorem case09llrllllrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 88580) :=
  EmptyBox.join 2 20022 case09llrllllrllrllll case09llrllllrllrlllr

theorem case09llrllllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) :=
  EmptyBox.join 28 88580 case09llrllllrllrlll case09llrllllrllrllr

theorem case09llrllllrllrlrllrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) 28 56147) :=
  EmptyBox.join 2 21896 case09llrllllrllrlrllrrrllll case09llrllllrllrlrllrrrlllr

theorem case09llrllllrllrlrllrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) 20 4048) :=
  EmptyBox.join 28 56147 case09llrllllrllrlrllrrrlll case09llrllllrllrlrllrrrllr

theorem case09llrllllrllrlrllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) 29 59017) :=
  EmptyBox.join 20 4048 case09llrllllrllrlrllrrrll case09llrllllrllrlrllrrrlr

theorem case09llrllllrllrlrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) 29 41608) :=
  EmptyBox.join 29 59017 case09llrllllrllrlrllrrrl case09llrllllrllrlrllrrrr

theorem case09llrllllrllrlrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) 4 7200) :=
  EmptyBox.join 29 41608 case09llrllllrllrlrllrrl case09llrllllrllrlrllrrr

theorem case09llrllllrllrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) 2 20237) :=
  EmptyBox.join 4 7200 case09llrllllrllrlrllrl case09llrllllrllrlrllrr

theorem case09llrllllrllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) 19 9421) :=
  EmptyBox.join 2 20237 case09llrllllrllrlrlll case09llrllllrllrlrllr

theorem case09llrllllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) 28 82919) :=
  EmptyBox.join 19 9421 case09llrllllrllrlrll case09llrllllrllrlrlr

theorem case09llrllllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) 5 8550) :=
  EmptyBox.join 28 82919 case09llrllllrllrlrl case09llrllllrllrlrr

theorem case09llrllllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) 29 70996) :=
  EmptyBox.join 5 8550 case09llrllllrllrll case09llrllllrllrlr

theorem case09llrllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 4 4241) :=
  EmptyBox.join 29 70996 case09llrllllrllrl case09llrllllrllrr

theorem case09llrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) :=
  EmptyBox.join 4 4241 case09llrllllrlll case09llrllllrllr

theorem case09llrllllrlrlllrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) 20 2873) :=
  EmptyBox.join 3 14517 case09llrllllrlrlllrllrrlll case09llrllllrlrlllrllrrllr

theorem case09llrllllrlrlllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) 29 65708) :=
  EmptyBox.join 20 2873 case09llrllllrlrlllrllrrll case09llrllllrlrlllrllrrlr

theorem case09llrllllrlrlllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) 29 45453) :=
  EmptyBox.join 29 65708 case09llrllllrlrlllrllrrl case09llrllllrlrlllrllrrr

theorem case09llrllllrlrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) 2 20375) :=
  EmptyBox.join 29 45453 case09llrllllrlrlllrllrl case09llrllllrlrlllrllrr

theorem case09llrllllrlrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 28 84358) :=
  EmptyBox.join 2 20375 case09llrllllrlrlllrlll case09llrllllrlrlllrllr

theorem case09llrllllrlrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) :=
  EmptyBox.join 28 84358 case09llrllllrlrlllrll case09llrllllrlrlllrlr

theorem case09llrllllrlrlllrrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) 19 5682) :=
  EmptyBox.join 4 9499 case09llrllllrlrlllrrlrlllll case09llrllllrlrlllrrlrllllr

theorem case09llrllllrlrlllrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) 28 72774) :=
  EmptyBox.join 19 5682 case09llrllllrlrlllrrlrllll case09llrllllrlrlllrrlrlllr

theorem case09llrllllrlrlllrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) 20 2985) :=
  EmptyBox.join 28 72774 case09llrllllrlrlllrrlrlll case09llrllllrlrlllrrlrllr

theorem case09llrllllrlrlllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) 29 65494) :=
  EmptyBox.join 20 2985 case09llrllllrlrlllrrlrll case09llrllllrlrlllrrlrlr

theorem case09llrllllrlrlllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 40373) :=
  EmptyBox.join 29 65494 case09llrllllrlrlllrrlrl case09llrllllrlrlllrrlrr

theorem case09llrllllrlrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) :=
  EmptyBox.join 29 40373 case09llrllllrlrlllrrll case09llrllllrlrlllrrlr

theorem case09llrllllrlrlllrrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) 19 5926) :=
  EmptyBox.join 4 9499 case09llrllllrlrlllrrrrlrll case09llrllllrlrlllrrrrlrlr

theorem case09llrllllrlrlllrrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) 29 53711) :=
  EmptyBox.join 19 5926 case09llrllllrlrlllrrrrlrl case09llrllllrlrlllrrrrlrr

theorem case09llrllllrlrlllrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) 29 65116) :=
  EmptyBox.join 29 53711 case09llrllllrlrlllrrrrll case09llrllllrlrlllrrrrlr

theorem case09llrllllrlrlllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) 29 45453) :=
  EmptyBox.join 29 65116 case09llrllllrlrlllrrrrl case09llrllllrlrlllrrrrr

theorem case09llrllllrlrlllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) 2 20242) :=
  EmptyBox.join 29 45453 case09llrllllrlrlllrrrl case09llrllllrlrlllrrrr

theorem case09llrllllrlrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) 4 8396) :=
  EmptyBox.join 2 20242 case09llrllllrlrlllrrl case09llrllllrlrlllrrr

theorem case09llrllllrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) 4 6393) :=
  EmptyBox.join 4 8396 case09llrllllrlrlllrl case09llrllllrlrlllrr

theorem case09llrllllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 20 4014) :=
  EmptyBox.join 4 6393 case09llrllllrlrllll case09llrllllrlrlllr

theorem case09llrllllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) :=
  EmptyBox.join 20 4014 case09llrllllrlrlll case09llrllllrlrllr

theorem case09llrllllrlrlrrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) 29 67165) :=
  EmptyBox.join 5 9510 case09llrllllrlrlrrlllrrll case09llrllllrlrlrrlllrrlr

theorem case09llrllllrlrlrrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) 29 45453) :=
  EmptyBox.join 29 67165 case09llrllllrlrlrrlllrrl case09llrllllrlrlrrlllrrr

theorem case09llrllllrlrlrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) 2 18699) :=
  EmptyBox.join 29 45453 case09llrllllrlrlrrlllrl case09llrllllrlrlrrlllrr

theorem case09llrllllrlrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) 28 86174) :=
  EmptyBox.join 2 18699 case09llrllllrlrlrrllll case09llrllllrlrlrrlllr

theorem case09llrllllrlrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 20 3952) :=
  EmptyBox.join 28 86174 case09llrllllrlrlrrlll case09llrllllrlrlrrllr

theorem case09llrllllrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) :=
  EmptyBox.join 20 3952 case09llrllllrlrlrrll case09llrllllrlrlrrlr

theorem case09llrllllrlrlrrrrlrlllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 28 59620) 19 5804) 4 9406) 20 1692) :=
  EmptyBox.join 3 14363 case09llrllllrlrlrrrrlrlllllrrl case09llrllllrlrlrrrrlrlllllrrr

theorem case09llrllllrlrlrrrrlrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 28 59620) 19 5804) 4 9406) :=
  EmptyBox.join 20 1692 case09llrllllrlrlrrrrlrlllllrl case09llrllllrlrlrrrrlrlllllrr

theorem case09llrllllrlrlrrrrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 28 59620) 19 5804) :=
  EmptyBox.join 4 9406 case09llrllllrlrlrrrrlrllllll case09llrllllrlrlrrrrlrlllllr

theorem case09llrllllrlrlrrrrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 28 59620) :=
  EmptyBox.join 19 5804 case09llrllllrlrlrrrrlrlllll case09llrllllrlrlrrrrlrllllr

theorem case09llrllllrlrlrrrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) :=
  EmptyBox.join 28 59620 case09llrllllrlrlrrrrlrllll case09llrllllrlrlrrrrlrlllr

theorem case09llrllllrlrlrrrrlrllrllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) 4 9406) 29 63280) 3 14809) 28 25248) 29 60389) :=
  EmptyBox.join 4 10085 case09llrllllrlrlrrrrlrllrllrlrrll case09llrllllrlrlrrrrlrllrllrlrrlr

theorem case09llrllllrlrlrrrrlrllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) 4 9406) 29 63280) 3 14809) 28 25248) :=
  EmptyBox.join 29 60389 case09llrllllrlrlrrrrlrllrllrlrrl case09llrllllrlrlrrrrlrllrllrlrrr

theorem case09llrllllrlrlrrrrlrllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) 4 9406) 29 63280) 3 14809) :=
  EmptyBox.join 28 25248 case09llrllllrlrlrrrrlrllrllrlrl case09llrllllrlrlrrrrlrllrllrlrr

theorem case09llrllllrlrlrrrrlrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) 4 9406) 29 63280) :=
  EmptyBox.join 3 14809 case09llrllllrlrlrrrrlrllrllrll case09llrllllrlrlrrrrlrllrllrlr

theorem case09llrllllrlrlrrrrlrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) 4 9406) :=
  EmptyBox.join 29 63280 case09llrllllrlrlrrrrlrllrllrl case09llrllllrlrlrrrrlrllrllrr

theorem case09llrllllrlrlrrrrlrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) 28 58269) :=
  EmptyBox.join 4 9406 case09llrllllrlrlrrrrlrllrlll case09llrllllrlrlrrrrlrllrllr

theorem case09llrllllrlrlrrrrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) 19 6151) :=
  EmptyBox.join 28 58269 case09llrllllrlrlrrrrlrllrll case09llrllllrlrlrrrrlrllrlr

theorem case09llrllllrlrlrrrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 29 54456) :=
  EmptyBox.join 19 6151 case09llrllllrlrlrrrrlrllrl case09llrllllrlrlrrrrlrllrr

theorem case09llrllllrlrlrrrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) :=
  EmptyBox.join 29 54456 case09llrllllrlrlrrrrlrlll case09llrllllrlrlrrrrlrllr

theorem case09llrllllrlrlrrrrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) :=
  EmptyBox.join 29 54456 case09llrllllrlrlrrrrlrlrlll case09llrllllrlrlrrrrlrlrllr

theorem case09llrllllrlrlrrrrlrlrlrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 29 54658) 25 11234) 25 16386) :=
  EmptyBox.join 3 14921 case09llrllllrlrlrrrrlrlrlrllrrll case09llrllllrlrlrrrrlrlrlrllrrlr

theorem case09llrllllrlrlrrrrlrlrlrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 29 54658) 25 11234) :=
  EmptyBox.join 25 16386 case09llrllllrlrlrrrrlrlrlrllrrl case09llrllllrlrlrrrrlrlrlrllrrr

theorem case09llrllllrlrlrrrrlrlrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 29 54658) :=
  EmptyBox.join 25 11234 case09llrllllrlrlrrrrlrlrlrllrl case09llrllllrlrlrrrrlrlrlrllrr

theorem case09llrllllrlrlrrrrlrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) :=
  EmptyBox.join 29 54658 case09llrllllrlrlrrrrlrlrlrlll case09llrllllrlrlrrrrlrlrlrllr

theorem case09llrllllrlrlrrrrlrlrlrlrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 60486) 25 10567) 25 16386) :=
  EmptyBox.join 5 10257 case09llrllllrlrlrrrrlrlrlrlrrllrll case09llrllllrlrlrrrrlrlrlrlrrllrlr

theorem case09llrllllrlrlrrrrlrlrlrlrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 60486) 25 10567) :=
  EmptyBox.join 25 16386 case09llrllllrlrlrrrrlrlrlrlrrllrl case09llrllllrlrlrrrrlrlrlrlrrllrr

theorem case09llrllllrlrlrrrrlrlrlrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 60486) :=
  EmptyBox.join 25 10567 case09llrllllrlrlrrrrlrlrlrlrrlll case09llrllllrlrlrrrrlrlrlrlrrllr

theorem case09llrllllrlrlrrrrlrlrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) :=
  EmptyBox.join 29 60486 case09llrllllrlrlrrrrlrlrlrlrrll case09llrllllrlrlrrrrlrlrlrlrrlr

theorem case09llrllllrlrlrrrrlrlrlrlrrrrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) 19 3154) 25 11507) 25 16386) 28 25005) 28 43635) :=
  EmptyBox.join 5 10193 case09llrllllrlrlrrrrlrlrlrlrrrrrrlrll case09llrllllrlrlrrrrlrlrlrlrrrrrrlrlr

theorem case09llrllllrlrlrrrrlrlrlrlrrrrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) 19 3154) 25 11507) 25 16386) 28 25005) :=
  EmptyBox.join 28 43635 case09llrllllrlrlrrrrlrlrlrlrrrrrrlrl case09llrllllrlrlrrrrlrlrlrlrrrrrrlrr

theorem case09llrllllrlrlrrrrlrlrlrlrrrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) 19 3154) 25 11507) 25 16386) :=
  EmptyBox.join 28 25005 case09llrllllrlrlrrrrlrlrlrlrrrrrrll case09llrllllrlrlrrrrlrlrlrlrrrrrrlr

theorem case09llrllllrlrlrrrrlrlrlrlrrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) 19 3154) 25 11507) :=
  EmptyBox.join 25 16386 case09llrllllrlrlrrrrlrlrlrlrrrrrrl case09llrllllrlrlrrrrlrlrlrlrrrrrrr

theorem case09llrllllrlrlrrrrlrlrlrlrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) 19 3154) :=
  EmptyBox.join 25 11507 case09llrllllrlrlrrrrlrlrlrlrrrrrl case09llrllllrlrlrrrrlrlrlrlrrrrrr

theorem case09llrllllrlrlrrrrlrlrlrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) 29 54456) :=
  EmptyBox.join 19 3154 case09llrllllrlrlrrrrlrlrlrlrrrrl case09llrllllrlrlrrrrlrlrlrlrrrrr

theorem case09llrllllrlrlrrrrlrlrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) 3 14368) :=
  EmptyBox.join 29 54456 case09llrllllrlrlrrrrlrlrlrlrrrl case09llrllllrlrlrrrrlrlrlrlrrrr

theorem case09llrllllrlrlrrrrlrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) 20 1621) :=
  EmptyBox.join 3 14368 case09llrllllrlrlrrrrlrlrlrlrrl case09llrllllrlrlrrrrlrlrlrlrrr

theorem case09llrllllrlrlrrrrlrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) 4 9852) :=
  EmptyBox.join 20 1621 case09llrllllrlrlrrrrlrlrlrlrl case09llrllllrlrlrrrrlrlrlrlrr

theorem case09llrllllrlrlrrrrlrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) 19 6697) :=
  EmptyBox.join 4 9852 case09llrllllrlrlrrrrlrlrlrll case09llrllllrlrlrrrrlrlrlrlr

theorem case09llrllllrlrlrrrrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) 2 21993) :=
  EmptyBox.join 19 6697 case09llrllllrlrlrrrrlrlrlrl case09llrllllrlrlrrrrlrlrlrr

theorem case09llrllllrlrlrrrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) 28 59929) :=
  EmptyBox.join 2 21993 case09llrllllrlrlrrrrlrlrll case09llrllllrlrlrrrrlrlrlr

theorem case09llrllllrlrlrrrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) 5 9592) :=
  EmptyBox.join 28 59929 case09llrllllrlrlrrrrlrlrl case09llrllllrlrlrrrrlrlrr

theorem case09llrllllrlrlrrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) 29 66889) :=
  EmptyBox.join 5 9592 case09llrllllrlrlrrrrlrll case09llrllllrlrlrrrrlrlr

theorem case09llrllllrlrlrrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) 4 8235) :=
  EmptyBox.join 29 66889 case09llrllllrlrlrrrrlrl case09llrllllrlrlrrrrlrr

theorem case09llrllllrlrlrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) 20 4011) :=
  EmptyBox.join 4 8235 case09llrllllrlrlrrrrll case09llrllllrlrlrrrrlr

theorem case09llrllllrlrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) 29 45453) :=
  EmptyBox.join 20 4011 case09llrllllrlrlrrrrl case09llrllllrlrlrrrrr

theorem case09llrllllrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) 2 20375) :=
  EmptyBox.join 29 45453 case09llrllllrlrlrrrl case09llrllllrlrlrrrr

theorem case09llrllllrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) 4 4386) :=
  EmptyBox.join 2 20375 case09llrllllrlrlrrl case09llrllllrlrlrrr

theorem case09llrllllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) 5 8415) :=
  EmptyBox.join 4 4386 case09llrllllrlrlrl case09llrllllrlrlrr

theorem case09llrllllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) 29 77625) :=
  EmptyBox.join 5 8415 case09llrllllrlrll case09llrllllrlrlr

theorem case09llrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) 3 12900) :=
  EmptyBox.join 29 77625 case09llrllllrlrl case09llrllllrlrr

theorem case09llrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) 20 5807) :=
  EmptyBox.join 3 12900 case09llrllllrll case09llrllllrlr

theorem case09llrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 5 5883) :=
  EmptyBox.join 20 5807 case09llrllllrl case09llrllllrr

theorem case09llrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) :=
  EmptyBox.join 5 5883 case09llrlllll case09llrllllr

theorem case09llrlllrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 5 3685) 4 15312) :=
  EmptyBox.join 5 7941 case09llrlllrlllrll case09llrlllrlllrlr

theorem case09llrlllrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 5 3685) :=
  EmptyBox.join 4 15312 case09llrlllrlllrl case09llrlllrlllrr

theorem case09llrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) :=
  EmptyBox.join 5 3685 case09llrlllrllll case09llrlllrlllr

theorem case09llrlllrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 20 4898) 3 14335) :=
  EmptyBox.join 4 13313 case09llrlllrllrllllll case09llrlllrllrlllllr

theorem case09llrlllrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 20 4898) :=
  EmptyBox.join 3 14335 case09llrlllrllrlllll case09llrlllrllrllllr

theorem case09llrlllrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) :=
  EmptyBox.join 20 4898 case09llrlllrllrllll case09llrlllrllrlllr

theorem case09llrlllrllrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) 19 6467) :=
  EmptyBox.join 5 8601 case09llrlllrllrllrllllll case09llrlllrllrllrlllllr

theorem case09llrlllrllrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) :=
  EmptyBox.join 19 6467 case09llrlllrllrllrlllll case09llrlllrllrllrllllr

theorem case09llrlllrllrllrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) 11 21778) 3 12550) 28 50445) :=
  EmptyBox.join 2 21037 case09llrlllrllrllrlllrllll case09llrlllrllrllrlllrlllr

theorem case09llrlllrllrllrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) 11 21778) 3 12550) :=
  EmptyBox.join 28 50445 case09llrlllrllrllrlllrlll case09llrlllrllrllrlllrllr

theorem case09llrlllrllrllrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) 11 21778) :=
  EmptyBox.join 3 12550 case09llrlllrllrllrlllrll case09llrlllrllrllrlllrlr

theorem case09llrlllrllrllrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) 2 19424) :=
  EmptyBox.join 11 21778 case09llrlllrllrllrlllrl case09llrlllrllrllrlllrr

theorem case09llrlllrllrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 28 68879) :=
  EmptyBox.join 2 19424 case09llrlllrllrllrllll case09llrlllrllrllrlllr

theorem case09llrlllrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) :=
  EmptyBox.join 28 68879 case09llrlllrllrllrlll case09llrlllrllrllrllr

theorem case09llrlllrllrllrlrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) 20 5610) 2 19274) 3 14004) 28 52582) 20 2817) :=
  EmptyBox.join 3 11393 case09llrlllrllrllrlrllrllrl case09llrlllrllrllrlrllrllrr

theorem case09llrlllrllrllrlrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) 20 5610) 2 19274) 3 14004) 28 52582) :=
  EmptyBox.join 20 2817 case09llrlllrllrllrlrllrlll case09llrlllrllrllrlrllrllr

theorem case09llrlllrllrllrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) 20 5610) 2 19274) 3 14004) :=
  EmptyBox.join 28 52582 case09llrlllrllrllrlrllrll case09llrlllrllrllrlrllrlr

theorem case09llrlllrllrllrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) 20 5610) 2 19274) :=
  EmptyBox.join 3 14004 case09llrlllrllrllrlrllrl case09llrlllrllrllrlrllrr

theorem case09llrlllrllrllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) 20 5610) :=
  EmptyBox.join 2 19274 case09llrlllrllrllrlrlll case09llrlllrllrllrlrllr

theorem case09llrlllrllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) :=
  EmptyBox.join 20 5610 case09llrlllrllrllrlrll case09llrlllrllrllrlrlr

theorem case09llrlllrllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) 5 9078) :=
  EmptyBox.join 28 61426 case09llrlllrllrllrlrrl case09llrlllrllrllrlrrr

theorem case09llrlllrllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 4 13074) :=
  EmptyBox.join 5 9078 case09llrlllrllrllrlrl case09llrlllrllrllrlrr

theorem case09llrlllrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) :=
  EmptyBox.join 4 13074 case09llrlllrllrllrll case09llrlllrllrllrlr

theorem case09llrlllrllrllrrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) 4 13144) 2 19732) :=
  EmptyBox.join 2 21363 case09llrlllrllrllrrllllrl case09llrlllrllrllrrllllrr

theorem case09llrlllrllrllrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) 4 13144) :=
  EmptyBox.join 2 19732 case09llrlllrllrllrrlllll case09llrlllrllrllrrllllr

theorem case09llrlllrllrllrrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) 4 13144) 2 19894) 19 6981) :=
  EmptyBox.join 3 11303 case09llrlllrllrllrrlllrlll case09llrlllrllrllrrlllrllr

theorem case09llrlllrllrllrrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) 4 13144) 2 19894) :=
  EmptyBox.join 19 6981 case09llrlllrllrllrrlllrll case09llrlllrllrllrrlllrlr

theorem case09llrlllrllrllrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) 4 13144) :=
  EmptyBox.join 2 19894 case09llrlllrllrllrrlllrl case09llrlllrllrllrrlllrr

theorem case09llrlllrllrllrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 20 5200) :=
  EmptyBox.join 4 13144 case09llrlllrllrllrrllll case09llrlllrllrllrrlllr

theorem case09llrlllrllrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) :=
  EmptyBox.join 20 5200 case09llrlllrllrllrrlll case09llrlllrllrllrrllr

theorem case09llrlllrllrllrrlrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) 2 21783) :=
  EmptyBox.join 4 12121 case09llrlllrllrllrrlrllrllll case09llrlllrllrllrrlrllrlllr

theorem case09llrlllrllrllrrlrllrllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) 2 21783) 4 12112) 3 11374) 20 2594) :=
  EmptyBox.join 5 9870 case09llrlllrllrllrrlrllrllrrrrl case09llrlllrllrllrrlrllrllrrrrr

theorem case09llrlllrllrllrrlrllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) 2 21783) 4 12112) 3 11374) :=
  EmptyBox.join 20 2594 case09llrlllrllrllrrlrllrllrrrl case09llrlllrllrllrrlrllrllrrrr

theorem case09llrlllrllrllrrlrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) 2 21783) 4 12112) :=
  EmptyBox.join 3 11374 case09llrlllrllrllrrlrllrllrrl case09llrlllrllrllrrlrllrllrrr

theorem case09llrlllrllrllrrlrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) 2 21783) :=
  EmptyBox.join 4 12112 case09llrlllrllrllrrlrllrllrl case09llrlllrllrllrrlrllrllrr

theorem case09llrlllrllrllrrlrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 4941) :=
  EmptyBox.join 2 21783 case09llrlllrllrllrrlrllrlll case09llrlllrllrllrrlrllrllr

theorem case09llrlllrllrllrrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) :=
  EmptyBox.join 20 4941 case09llrlllrllrllrrlrllrll case09llrlllrllrllrrlrllrlr

theorem case09llrlllrllrllrrlrllrrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 5454) 3 11361) 20 2273) 2 21649) 5 9864) :=
  EmptyBox.join 4 14167 case09llrlllrllrllrrlrllrrlrrrrl case09llrlllrllrllrrlrllrrlrrrrr

theorem case09llrlllrllrllrrlrllrrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 5454) 3 11361) 20 2273) 2 21649) :=
  EmptyBox.join 5 9864 case09llrlllrllrllrrlrllrrlrrrl case09llrlllrllrllrrlrllrrlrrrr

theorem case09llrlllrllrllrrlrllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 5454) 3 11361) 20 2273) :=
  EmptyBox.join 2 21649 case09llrlllrllrllrrlrllrrlrrl case09llrlllrllrllrrlrllrrlrrr

theorem case09llrlllrllrllrrlrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 5454) 3 11361) :=
  EmptyBox.join 20 2273 case09llrlllrllrllrrlrllrrlrl case09llrlllrllrllrrlrllrrlrr

theorem case09llrlllrllrllrrlrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) 20 5454) :=
  EmptyBox.join 3 11361 case09llrlllrllrllrrlrllrrll case09llrlllrllrllrrlrllrrlr

theorem case09llrlllrllrllrrlrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) 4 13401) :=
  EmptyBox.join 20 5454 case09llrlllrllrllrrlrllrrl case09llrlllrllrllrrlrllrrr

theorem case09llrlllrllrllrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) 2 19998) :=
  EmptyBox.join 4 13401 case09llrlllrllrllrrlrllrl case09llrlllrllrllrrlrllrr

theorem case09llrlllrllrllrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) 19 9271) :=
  EmptyBox.join 2 19998 case09llrlllrllrllrrlrlll case09llrlllrllrllrrlrllr

theorem case09llrlllrllrllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) 28 66714) :=
  EmptyBox.join 19 9271 case09llrlllrllrllrrlrll case09llrlllrllrllrrlrlr

theorem case09llrlllrllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 5 8619) :=
  EmptyBox.join 28 66714 case09llrlllrllrllrrlrl case09llrlllrllrllrrlrr

theorem case09llrlllrllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) :=
  EmptyBox.join 5 8619 case09llrlllrllrllrrll case09llrlllrllrllrrlr

theorem case09llrlllrllrllrrrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65289) 19 6137) :=
  EmptyBox.join 2 20351 case09llrlllrllrllrrrlllllll case09llrlllrllrllrrrllllllr

theorem case09llrlllrllrllrrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65289) :=
  EmptyBox.join 19 6137 case09llrlllrllrllrrrllllll case09llrlllrllrllrrrlllllr

theorem case09llrlllrllrllrrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) :=
  EmptyBox.join 28 65289 case09llrlllrllrllrrrlllll case09llrlllrllrllrrrllllr

theorem case09llrlllrllrllrrrlllrllrrlrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) 5 7950) 20 3910) 4 11750) 2 21589) 20 2725) :=
  EmptyBox.join 3 13505 case09llrlllrllrllrrrlllrllrrlrlrlrrrl case09llrlllrllrllrrrlllrllrrlrlrlrrrr

theorem case09llrlllrllrllrrrlllrllrrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) 5 7950) 20 3910) 4 11750) 2 21589) :=
  EmptyBox.join 20 2725 case09llrlllrllrllrrrlllrllrrlrlrlrrl case09llrlllrllrllrrrlllrllrrlrlrlrrr

theorem case09llrlllrllrllrrrlllrllrrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) 5 7950) 20 3910) 4 11750) :=
  EmptyBox.join 2 21589 case09llrlllrllrllrrrlllrllrrlrlrlrl case09llrlllrllrllrrrlllrllrrlrlrlrr

theorem case09llrlllrllrllrrrlllrllrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) 5 7950) 20 3910) :=
  EmptyBox.join 4 11750 case09llrlllrllrllrrrlllrllrrlrlrll case09llrlllrllrllrrrlllrllrrlrlrlr

theorem case09llrlllrllrllrrrlllrllrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) 5 7950) :=
  EmptyBox.join 20 3910 case09llrlllrllrllrrrlllrllrrlrlrl case09llrlllrllrllrrrlllrllrrlrlrr

theorem case09llrlllrllrllrrrlllrllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) 25 16386) :=
  EmptyBox.join 5 7950 case09llrlllrllrllrrrlllrllrrlrll case09llrlllrllrllrrrlllrllrrlrlr

theorem case09llrlllrllrllrrrlllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) 25 10826) :=
  EmptyBox.join 25 16386 case09llrlllrllrllrrrlllrllrrlrl case09llrlllrllrllrrrlllrllrrlrr

theorem case09llrlllrllrllrrrlllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) 3 14264) :=
  EmptyBox.join 25 10826 case09llrlllrllrllrrrlllrllrrll case09llrlllrllrllrrrlllrllrrlr

theorem case09llrlllrllrllrrrlllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) 20 1962) :=
  EmptyBox.join 3 14264 case09llrlllrllrllrrrlllrllrrl case09llrlllrllrllrrrlllrllrrr

theorem case09llrlllrllrllrrrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) 2 20375) :=
  EmptyBox.join 20 1962 case09llrlllrllrllrrrlllrllrl case09llrlllrllrllrrrlllrllrr

theorem case09llrlllrllrllrrrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) 19 6683) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrlllrlll case09llrlllrllrllrrrlllrllr

theorem case09llrlllrllrllrrrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) 28 65254) :=
  EmptyBox.join 19 6683 case09llrlllrllrllrrrlllrll case09llrlllrllrllrrrlllrlr

theorem case09llrlllrllrllrrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 29 49726) :=
  EmptyBox.join 28 65254 case09llrlllrllrllrrrlllrl case09llrlllrllrllrrrlllrr

theorem case09llrlllrllrllrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) :=
  EmptyBox.join 29 49726 case09llrlllrllrllrrrllll case09llrlllrllrllrrrlllr

theorem case09llrlllrllrllrrrllrllrllrrrrlllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) 4 11750) 19 4348) 3 13560) 1 26847) 2 22459) :=
  EmptyBox.join 4 12174 case09llrlllrllrllrrrllrllrllrrrrlllrrllrl case09llrlllrllrllrrrllrllrllrrrrlllrrllrr

theorem case09llrlllrllrllrrrllrllrllrrrrlllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) 4 11750) 19 4348) 3 13560) 1 26847) :=
  EmptyBox.join 2 22459 case09llrlllrllrllrrrllrllrllrrrrlllrrlll case09llrlllrllrllrrrllrllrllrrrrlllrrllr

theorem case09llrlllrllrllrrrllrllrllrrrrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) 4 11750) 19 4348) 3 13560) :=
  EmptyBox.join 1 26847 case09llrlllrllrllrrrllrllrllrrrrlllrrll case09llrlllrllrllrrrllrllrllrrrrlllrrlr

theorem case09llrlllrllrllrrrllrllrllrrrrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) 4 11750) 19 4348) :=
  EmptyBox.join 3 13560 case09llrlllrllrllrrrllrllrllrrrrlllrrl case09llrlllrllrllrrrllrllrllrrrrlllrrr

theorem case09llrlllrllrllrrrllrllrllrrrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) 4 11750) :=
  EmptyBox.join 19 4348 case09llrlllrllrllrrrllrllrllrrrrlllrl case09llrlllrllrllrrrllrllrllrrrrlllrr

theorem case09llrlllrllrllrrrllrllrllrrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) 20 4008) :=
  EmptyBox.join 4 11750 case09llrlllrllrllrrrllrllrllrrrrllll case09llrlllrllrllrrrllrllrllrrrrlllr

theorem case09llrlllrllrllrrrllrllrllrrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) 5 10097) :=
  EmptyBox.join 20 4008 case09llrlllrllrllrrrllrllrllrrrrlll case09llrlllrllrllrrrllrllrllrrrrllr

theorem case09llrlllrllrllrrrllrllrllrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) 25 16386) :=
  EmptyBox.join 5 10097 case09llrlllrllrllrrrllrllrllrrrrll case09llrlllrllrllrrrllrllrllrrrrlr

theorem case09llrlllrllrllrrrllrllrllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) 25 10752) :=
  EmptyBox.join 25 16386 case09llrlllrllrllrrrllrllrllrrrrl case09llrlllrllrllrrrllrllrllrrrrr

theorem case09llrlllrllrllrrrllrllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) 2 21766) :=
  EmptyBox.join 25 10752 case09llrlllrllrllrrrllrllrllrrrl case09llrlllrllrllrrrllrllrllrrrr

theorem case09llrlllrllrllrrrllrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) 20 2210) :=
  EmptyBox.join 2 21766 case09llrlllrllrllrrrllrllrllrrl case09llrlllrllrllrrrllrllrllrrr

theorem case09llrlllrllrllrrrllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) 29 49726) :=
  EmptyBox.join 20 2210 case09llrlllrllrllrrrllrllrllrl case09llrlllrllrllrrrllrllrllrr

theorem case09llrlllrllrllrrrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) 19 7085) :=
  EmptyBox.join 29 49726 case09llrlllrllrllrrrllrllrlll case09llrlllrllrllrrrllrllrllr

theorem case09llrlllrllrllrrrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 28 47527) :=
  EmptyBox.join 19 7085 case09llrlllrllrllrrrllrllrll case09llrlllrllrllrrrllrllrlr

theorem case09llrlllrllrllrrrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) :=
  EmptyBox.join 28 47527 case09llrlllrllrllrrrllrllrl case09llrlllrllrllrrrllrllrr

theorem case09llrlllrllrllrrrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrllrlll case09llrlllrllrllrrrllrllr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) 19 4547) 1 23265) 4 12172) 2 22580) 3 14795) :=
  EmptyBox.join 5 9571 case09llrlllrllrllrrrllrlrrrlrlrlrlrllrll case09llrlllrllrllrrrllrlrrrlrlrlrlrllrlr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) 19 4547) 1 23265) 4 12172) 2 22580) :=
  EmptyBox.join 3 14795 case09llrlllrllrllrrrllrlrrrlrlrlrlrllrl case09llrlllrllrllrrrllrlrrrlrlrlrlrllrr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) 19 4547) 1 23265) 4 12172) :=
  EmptyBox.join 2 22580 case09llrlllrllrllrrrllrlrrrlrlrlrlrlll case09llrlllrllrllrrrllrlrrrlrlrlrlrllr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) 19 4547) 1 23265) :=
  EmptyBox.join 4 12172 case09llrlllrllrllrrrllrlrrrlrlrlrlrll case09llrlllrllrllrrrllrlrrrlrlrlrlrlr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) 19 4547) :=
  EmptyBox.join 1 23265 case09llrlllrllrllrrrllrlrrrlrlrlrlrl case09llrlllrllrllrrrllrlrrrlrlrlrlrr

theorem case09llrlllrllrllrrrllrlrrrlrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) 3 15528) :=
  EmptyBox.join 19 4547 case09llrlllrllrllrrrllrlrrrlrlrlrll case09llrlllrllrllrrrllrlrrrlrlrlrlr

theorem case09llrlllrllrllrrrllrlrrrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) 4 11750) :=
  EmptyBox.join 3 15528 case09llrlllrllrllrrrllrlrrrlrlrlrl case09llrlllrllrllrrrllrlrrrlrlrlrr

theorem case09llrlllrllrllrrrllrlrrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) 25 16386) :=
  EmptyBox.join 4 11750 case09llrlllrllrllrrrllrlrrrlrlrll case09llrlllrllrllrrrllrlrrrlrlrlr

theorem case09llrlllrllrllrrrllrlrrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) 25 11006) :=
  EmptyBox.join 25 16386 case09llrlllrllrllrrrllrlrrrlrlrl case09llrlllrllrllrrrllrlrrrlrlrr

theorem case09llrlllrllrllrrrllrlrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) 5 9950) :=
  EmptyBox.join 25 11006 case09llrlllrllrllrrrllrlrrrlrll case09llrlllrllrllrrrllrlrrrlrlr

theorem case09llrlllrllrllrrrllrlrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) 2 21992) :=
  EmptyBox.join 5 9950 case09llrlllrllrllrrrllrlrrrlrl case09llrlllrllrllrrrllrlrrrlrr

theorem case09llrlllrllrllrrrllrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) 19 6725) :=
  EmptyBox.join 2 21992 case09llrlllrllrllrrrllrlrrrll case09llrlllrllrllrrrllrlrrrlr

theorem case09llrlllrllrllrrrllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) 20 2611) :=
  EmptyBox.join 19 6725 case09llrlllrllrllrrrllrlrrrl case09llrlllrllrllrrrllrlrrrr

theorem case09llrlllrllrllrrrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) 2 20375) :=
  EmptyBox.join 20 2611 case09llrlllrllrllrrrllrlrrl case09llrlllrllrllrrrllrlrrr

theorem case09llrlllrllrllrrrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) 3 14264) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrllrlrl case09llrlllrllrllrrrllrlrr

theorem case09llrlllrllrllrrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) 28 66252) :=
  EmptyBox.join 3 14264 case09llrlllrllrllrrrllrll case09llrlllrllrllrrrllrlr

theorem case09llrlllrllrllrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 5 9078) :=
  EmptyBox.join 28 66252 case09llrlllrllrllrrrllrl case09llrlllrllrllrrrllrr

theorem case09llrlllrllrllrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) :=
  EmptyBox.join 5 9078 case09llrlllrllrllrrrlll case09llrlllrllrllrrrllr

theorem case09llrlllrllrllrrrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60583) 4 13807) 19 7010) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrlrllllll case09llrlllrllrllrrrlrlllllr

theorem case09llrlllrllrllrrrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60583) 4 13807) :=
  EmptyBox.join 19 7010 case09llrlllrllrllrrrlrlllll case09llrlllrllrllrrrlrllllr

theorem case09llrlllrllrllrrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60583) :=
  EmptyBox.join 4 13807 case09llrlllrllrllrrrlrllll case09llrlllrllrllrrrlrlllr

theorem case09llrlllrllrllrrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) :=
  EmptyBox.join 28 60583 case09llrlllrllrllrrrlrlll case09llrlllrllrllrrrlrllr

theorem case09llrlllrllrllrrrlrlrllrrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 20 4230) 5 9973) 20 2744) :=
  EmptyBox.join 3 13374 case09llrlllrllrllrrrlrlrllrrlllllrl case09llrlllrllrllrrrlrlrllrrlllllrr

theorem case09llrlllrllrllrrrlrlrllrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 20 4230) 5 9973) :=
  EmptyBox.join 20 2744 case09llrlllrllrllrrrlrlrllrrllllll case09llrlllrllrllrrrlrlrllrrlllllr

theorem case09llrlllrllrllrrrlrlrllrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 20 4230) :=
  EmptyBox.join 5 9973 case09llrlllrllrllrrrlrlrllrrlllll case09llrlllrllrllrrrlrlrllrrllllr

theorem case09llrlllrllrllrrrlrlrllrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) :=
  EmptyBox.join 20 4230 case09llrlllrllrllrrrlrlrllrrllll case09llrlllrllrllrrrlrlrllrrlllr

theorem case09llrlllrllrllrrrlrlrllrrllrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 5 10079) 20 4315) 1 23265) 20 2963) :=
  EmptyBox.join 3 13492 case09llrlllrllrllrrrlrlrllrrllrlllrl case09llrlllrllrllrrrlrlrllrrllrlllrr

theorem case09llrlllrllrllrrrlrlrllrrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 5 10079) 20 4315) 1 23265) :=
  EmptyBox.join 20 2963 case09llrlllrllrllrrrlrlrllrrllrllll case09llrlllrllrllrrrlrlrllrrllrlllr

theorem case09llrlllrllrllrrrlrlrllrrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 5 10079) 20 4315) :=
  EmptyBox.join 1 23265 case09llrlllrllrllrrrlrlrllrrllrlll case09llrlllrllrllrrrlrlrllrrllrllr

theorem case09llrlllrllrllrrrlrlrllrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) 5 10079) :=
  EmptyBox.join 20 4315 case09llrlllrllrllrrrlrlrllrrllrll case09llrlllrllrllrrrlrlrllrrllrlr

theorem case09llrlllrllrllrrrlrlrllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) 2 21814) :=
  EmptyBox.join 5 10079 case09llrlllrllrllrrrlrlrllrrllrl case09llrlllrllrllrrrlrlrllrrllrr

theorem case09llrlllrllrllrrrlrlrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) 28 42561) :=
  EmptyBox.join 2 21814 case09llrlllrllrllrrrlrlrllrrlll case09llrlllrllrllrrrlrlrllrrllr

theorem case09llrlllrllrllrrrlrlrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) 19 7447) :=
  EmptyBox.join 28 42561 case09llrlllrllrllrrrlrlrllrrll case09llrlllrllrllrrrlrlrllrrlr

theorem case09llrlllrllrllrrrlrlrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) 2 20375) :=
  EmptyBox.join 19 7447 case09llrlllrllrllrrrlrlrllrrl case09llrlllrllrllrrrlrlrllrrr

theorem case09llrlllrllrllrrrlrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2021) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrlrlrllrl case09llrlllrllrllrrrlrlrllrr

theorem case09llrlllrllrllrrrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) :=
  EmptyBox.join 20 2021 case09llrlllrllrllrrrlrlrlll case09llrlllrllrllrrrlrlrllr

theorem case09llrlllrllrllrrrlrlrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2176) 19 8276) 2 20375) 2 21813) :=
  EmptyBox.join 5 10012 case09llrlllrllrllrrrlrlrlrrlrll case09llrlllrllrllrrrlrlrlrrlrlr

theorem case09llrlllrllrllrrrlrlrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2176) 19 8276) 2 20375) :=
  EmptyBox.join 2 21813 case09llrlllrllrllrrrlrlrlrrlrl case09llrlllrllrllrrrlrlrlrrlrr

theorem case09llrlllrllrllrrrlrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2176) 19 8276) :=
  EmptyBox.join 2 20375 case09llrlllrllrllrrrlrlrlrrll case09llrlllrllrllrrrlrlrlrrlr

theorem case09llrlllrllrllrrrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) 20 2176) :=
  EmptyBox.join 19 8276 case09llrlllrllrllrrrlrlrlrrl case09llrlllrllrllrrrlrlrlrrr

theorem case09llrlllrllrllrrrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) 4 13761) :=
  EmptyBox.join 20 2176 case09llrlllrllrllrrrlrlrlrl case09llrlllrllrllrrrlrlrlrr

theorem case09llrlllrllrllrrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) 28 60777) :=
  EmptyBox.join 4 13761 case09llrlllrllrllrrrlrlrll case09llrlllrllrllrrrlrlrlr

theorem case09llrlllrllrllrrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) 5 9078) :=
  EmptyBox.join 28 60777 case09llrlllrllrllrrrlrlrl case09llrlllrllrllrrrlrlrr

theorem case09llrlllrllrllrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) 3 14264) :=
  EmptyBox.join 5 9078 case09llrlllrllrllrrrlrll case09llrlllrllrllrrrlrlr

theorem case09llrlllrllrllrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) 4 12754) :=
  EmptyBox.join 3 14264 case09llrlllrllrllrrrlrl case09llrlllrllrllrrrlrr

theorem case09llrlllrllrllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) 20 5338) :=
  EmptyBox.join 4 12754 case09llrlllrllrllrrrll case09llrlllrllrllrrrlr

theorem case09llrlllrllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) 3 12729) :=
  EmptyBox.join 20 5338 case09llrlllrllrllrrrl case09llrlllrllrllrrrr

theorem case09llrlllrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) 29 45182) :=
  EmptyBox.join 3 12729 case09llrlllrllrllrrl case09llrlllrllrllrrr

theorem case09llrlllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 5 6393) :=
  EmptyBox.join 29 45182 case09llrlllrllrllrl case09llrlllrllrllrr

theorem case09llrlllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) :=
  EmptyBox.join 5 6393 case09llrlllrllrlll case09llrlllrllrllr

theorem case09llrlllrllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 5 4118) :=
  EmptyBox.join 5 8123 case09llrlllrllrlrlrl case09llrlllrllrlrlrr

theorem case09llrlllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) :=
  EmptyBox.join 5 4118 case09llrlllrllrlrll case09llrlllrllrlrlr

theorem case09llrlllrllrlrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 28 53335) :=
  EmptyBox.join 4 17365 case09llrlllrllrlrrlrlll case09llrlllrllrlrrlrllr

theorem case09llrlllrllrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) :=
  EmptyBox.join 28 53335 case09llrlllrllrlrrlrll case09llrlllrllrlrrlrlr

theorem case09llrlllrllrlrrlrrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) 2 19930) 20 2836) 2 21521) 19 9244) 20 5689) :=
  EmptyBox.join 3 11153 case09llrlllrllrlrrlrrlrrllll case09llrlllrllrlrrlrrlrrlllr

theorem case09llrlllrllrlrrlrrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) 2 19930) 20 2836) 2 21521) 19 9244) :=
  EmptyBox.join 20 5689 case09llrlllrllrlrrlrrlrrlll case09llrlllrllrlrrlrrlrrllr

theorem case09llrlllrllrlrrlrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) 2 19930) 20 2836) 2 21521) :=
  EmptyBox.join 19 9244 case09llrlllrllrlrrlrrlrrll case09llrlllrllrlrrlrrlrrlr

theorem case09llrlllrllrlrrlrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) 2 19930) 20 2836) :=
  EmptyBox.join 2 21521 case09llrlllrllrlrrlrrlrrl case09llrlllrllrlrrlrrlrrr

theorem case09llrlllrllrlrrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) 2 19930) :=
  EmptyBox.join 20 2836 case09llrlllrllrlrrlrrlrl case09llrlllrllrlrrlrrlrr

theorem case09llrlllrllrlrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) 4 17167) :=
  EmptyBox.join 2 19930 case09llrlllrllrlrrlrrll case09llrlllrllrlrrlrrlr

theorem case09llrlllrllrlrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) 5 8676) :=
  EmptyBox.join 4 17167 case09llrlllrllrlrrlrrl case09llrlllrllrlrrlrrr

theorem case09llrlllrllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) 5 6393) :=
  EmptyBox.join 5 8676 case09llrlllrllrlrrlrl case09llrlllrllrlrrlrr

theorem case09llrlllrllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) 3 12393) :=
  EmptyBox.join 5 6393 case09llrlllrllrlrrll case09llrlllrllrlrrlr

theorem case09llrlllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) 29 45182) :=
  EmptyBox.join 3 12393 case09llrlllrllrlrrl case09llrlllrllrlrrr

theorem case09llrlllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 15123) :=
  EmptyBox.join 29 45182 case09llrlllrllrlrl case09llrlllrllrlrr

theorem case09llrlllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) :=
  EmptyBox.join 4 15123 case09llrlllrllrll case09llrlllrllrlr

theorem case09llrlllrllrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 19 10666) :=
  EmptyBox.join 3 11818 case09llrlllrllrrlllll case09llrlllrllrrllllr

theorem case09llrlllrllrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) :=
  EmptyBox.join 19 10666 case09llrlllrllrrllll case09llrlllrllrrlllr

theorem case09llrlllrllrrllrrlrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 20 4127) 29 64404) 5 8404) 28 48783) 2 21751) :=
  EmptyBox.join 5 9552 case09llrlllrllrrllrrlrllllrlrl case09llrlllrllrrllrrlrllllrlrr

theorem case09llrlllrllrrllrrlrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 20 4127) 29 64404) 5 8404) 28 48783) :=
  EmptyBox.join 2 21751 case09llrlllrllrrllrrlrllllrll case09llrlllrllrrllrrlrllllrlr

theorem case09llrlllrllrrllrrlrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 20 4127) 29 64404) 5 8404) :=
  EmptyBox.join 28 48783 case09llrlllrllrrllrrlrllllrl case09llrlllrllrrllrrlrllllrr

theorem case09llrlllrllrrllrrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 20 4127) 29 64404) :=
  EmptyBox.join 5 8404 case09llrlllrllrrllrrlrlllll case09llrlllrllrrllrrlrllllr

theorem case09llrlllrllrrllrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 20 4127) :=
  EmptyBox.join 29 64404 case09llrlllrllrrllrrlrllll case09llrlllrllrrllrrlrlllr

theorem case09llrlllrllrrllrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) :=
  EmptyBox.join 20 4127 case09llrlllrllrrllrrlrlll case09llrlllrllrrllrrlrllr

theorem case09llrlllrllrrllrrlrlrlrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) 2 21175) 5 6984) 5 9327) 4 13403) 19 4130) :=
  EmptyBox.join 2 22053 case09llrlllrllrrllrrlrlrlrrrlrl case09llrlllrllrrllrrlrlrlrrrlrr

theorem case09llrlllrllrrllrrlrlrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) 2 21175) 5 6984) 5 9327) 4 13403) :=
  EmptyBox.join 19 4130 case09llrlllrllrrllrrlrlrlrrrll case09llrlllrllrrllrrlrlrlrrrlr

theorem case09llrlllrllrrllrrlrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) 2 21175) 5 6984) 5 9327) :=
  EmptyBox.join 4 13403 case09llrlllrllrrllrrlrlrlrrrl case09llrlllrllrrllrrlrlrlrrrr

theorem case09llrlllrllrrllrrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) 2 21175) 5 6984) :=
  EmptyBox.join 5 9327 case09llrlllrllrrllrrlrlrlrrl case09llrlllrllrrllrrlrlrlrrr

theorem case09llrlllrllrrllrrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) 2 21175) :=
  EmptyBox.join 5 6984 case09llrlllrllrrllrrlrlrlrl case09llrlllrllrrllrrlrlrlrr

theorem case09llrlllrllrrllrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) 3 15494) :=
  EmptyBox.join 2 21175 case09llrlllrllrrllrrlrlrll case09llrlllrllrrllrrlrlrlr

theorem case09llrlllrllrrllrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) 4 12529) :=
  EmptyBox.join 3 15494 case09llrlllrllrrllrrlrlrl case09llrlllrllrrllrrlrlrr

theorem case09llrlllrllrrllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) 19 9268) :=
  EmptyBox.join 4 12529 case09llrlllrllrrllrrlrll case09llrlllrllrrllrrlrlr

theorem case09llrlllrllrrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) 2 19661) :=
  EmptyBox.join 19 9268 case09llrlllrllrrllrrlrl case09llrlllrllrrllrrlrr

theorem case09llrlllrllrrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) 28 68187) :=
  EmptyBox.join 2 19661 case09llrlllrllrrllrrll case09llrlllrllrrllrrlr

theorem case09llrlllrllrrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) 5 4788) :=
  EmptyBox.join 28 68187 case09llrlllrllrrllrrl case09llrlllrllrrllrrr

theorem case09llrlllrllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) 3 13494) :=
  EmptyBox.join 5 4788 case09llrlllrllrrllrl case09llrlllrllrrllrr

theorem case09llrlllrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 29 73413) :=
  EmptyBox.join 3 13494 case09llrlllrllrrlll case09llrlllrllrrllr

theorem case09llrlllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) :=
  EmptyBox.join 29 73413 case09llrlllrllrrll case09llrlllrllrrlr

theorem case09llrlllrllrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 19 13823) 3 12393) 3 15058) :=
  EmptyBox.join 4 16572 case09llrlllrllrrrlrll case09llrlllrllrrrlrlr

theorem case09llrlllrllrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 19 13823) 3 12393) :=
  EmptyBox.join 3 15058 case09llrlllrllrrrlrl case09llrlllrllrrrlrr

theorem case09llrlllrllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) 19 13823) :=
  EmptyBox.join 3 12393 case09llrlllrllrrrll case09llrlllrllrrrlr

theorem case09llrlllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) 4 14609) :=
  EmptyBox.join 19 13823 case09llrlllrllrrrl case09llrlllrllrrrr

theorem case09llrlllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) 29 56001) :=
  EmptyBox.join 4 14609 case09llrlllrllrrl case09llrlllrllrrr

theorem case09llrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) 29 37348) :=
  EmptyBox.join 29 56001 case09llrlllrllrl case09llrlllrllrr

theorem case09llrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) 20 8030) :=
  EmptyBox.join 29 37348 case09llrlllrlll case09llrlllrllr

theorem case09llrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) 29 81761) :=
  EmptyBox.join 20 8030 case09llrlllrll case09llrlllrlr

theorem case09llrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 4 11023) :=
  EmptyBox.join 29 81761 case09llrlllrl case09llrlllrr

theorem case09llrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) :=
  EmptyBox.join 4 11023 case09llrllll case09llrlllr

theorem case09llrllrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 2 20375) 28 54123) 5 13054) :=
  EmptyBox.join 3 13347 case09llrllrllrllrlll case09llrllrllrllrllr

theorem case09llrllrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 2 20375) 28 54123) :=
  EmptyBox.join 5 13054 case09llrllrllrllrll case09llrllrllrllrlr

theorem case09llrllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 2 20375) :=
  EmptyBox.join 28 54123 case09llrllrllrllrl case09llrllrllrllrr

theorem case09llrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) :=
  EmptyBox.join 2 20375 case09llrllrllrlll case09llrllrllrllr

theorem case09llrllrllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 28 55701) 4 16759) 19 11403) :=
  EmptyBox.join 2 20375 case09llrllrllrlrllll case09llrllrllrlrlllr

theorem case09llrllrllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 28 55701) 4 16759) :=
  EmptyBox.join 19 11403 case09llrllrllrlrlll case09llrllrllrlrllr

theorem case09llrllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) 28 55701) :=
  EmptyBox.join 4 16759 case09llrllrllrlrll case09llrllrllrlrlr

theorem case09llrllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 4 14675) :=
  EmptyBox.join 28 55701 case09llrllrllrlrl case09llrllrllrlrr

theorem case09llrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) :=
  EmptyBox.join 4 14675 case09llrllrllrll case09llrllrllrlr

theorem case09llrllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) 28 64151) :=
  EmptyBox.join 2 20375 case09llrllrllrrll case09llrllrllrrlr

theorem case09llrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) 5 15042) :=
  EmptyBox.join 28 64151 case09llrllrllrrl case09llrllrllrrr

theorem case09llrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) 4 11023) :=
  EmptyBox.join 5 15042 case09llrllrllrl case09llrllrllrr

theorem case09llrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 28 89814) :=
  EmptyBox.join 4 11023 case09llrllrlll case09llrllrllr

theorem case09llrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) :=
  EmptyBox.join 28 89814 case09llrllrll case09llrllrlr

theorem case09llrllrrllrlllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) 4 9605) 20 5756) 29 66789) :=
  EmptyBox.join 2 20375 case09llrllrrllrlllllrlll case09llrllrrllrlllllrllr

theorem case09llrllrrllrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) 4 9605) 20 5756) :=
  EmptyBox.join 29 66789 case09llrllrrllrlllllrll case09llrllrrllrlllllrlr

theorem case09llrllrrllrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) 4 9605) :=
  EmptyBox.join 20 5756 case09llrllrrllrlllllrl case09llrllrrllrlllllrr

theorem case09llrllrrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) :=
  EmptyBox.join 4 9605 case09llrllrrllrllllll case09llrllrrllrlllllr

theorem case09llrllrrllrllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) 2 20154) :=
  EmptyBox.join 3 11704 case09llrllrrllrllllrrl case09llrllrrllrllllrrr

theorem case09llrllrrllrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) 4 14111) :=
  EmptyBox.join 2 20154 case09llrllrrllrllllrl case09llrllrrllrllllrr

theorem case09llrllrrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) 20 8002) :=
  EmptyBox.join 4 14111 case09llrllrrllrlllll case09llrllrrllrllllr

theorem case09llrllrrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) 5 14375) :=
  EmptyBox.join 20 8002 case09llrllrrllrllll case09llrllrrllrlllr

theorem case09llrllrrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) 28 79572) :=
  EmptyBox.join 5 14375 case09llrllrrllrlll case09llrllrrllrllr

theorem case09llrllrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) 29 77229) :=
  EmptyBox.join 28 79572 case09llrllrrllrll case09llrllrrllrlr

theorem case09llrllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 7353) :=
  EmptyBox.join 29 77229 case09llrllrrllrl case09llrllrrllrr

theorem case09llrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) :=
  EmptyBox.join 4 7353 case09llrllrrlll case09llrllrrllr

theorem case09llrllrrlrllrlllllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) 19 3114) 29 57744) :=
  EmptyBox.join 2 22051 case09llrllrrlrllrlllllrllrrll case09llrllrrlrllrlllllrllrrlr

theorem case09llrllrrlrllrlllllrllrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) 19 3114) 29 57744) 4 9049) 28 45971) :=
  EmptyBox.join 3 15005 case09llrllrrlrllrlllllrllrrrrll case09llrllrrlrllrlllllrllrrrrlr

theorem case09llrllrrlrllrlllllrllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) 19 3114) 29 57744) 4 9049) :=
  EmptyBox.join 28 45971 case09llrllrrlrllrlllllrllrrrrl case09llrllrrlrllrlllllrllrrrrr

theorem case09llrllrrlrllrlllllrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) 19 3114) 29 57744) :=
  EmptyBox.join 4 9049 case09llrllrrlrllrlllllrllrrrl case09llrllrrlrllrlllllrllrrrr

theorem case09llrllrrlrllrlllllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) 19 3114) :=
  EmptyBox.join 29 57744 case09llrllrrlrllrlllllrllrrl case09llrllrrlrllrlllllrllrrr

theorem case09llrllrrlrllrlllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) 28 23350) :=
  EmptyBox.join 19 3114 case09llrllrrlrllrlllllrllrl case09llrllrrlrllrlllllrllrr

theorem case09llrllrrlrllrlllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) 19 6725) :=
  EmptyBox.join 28 23350 case09llrllrrlrllrlllllrlll case09llrllrrlrllrlllllrllr

theorem case09llrllrrlrllrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) 28 56128) :=
  EmptyBox.join 19 6725 case09llrllrrlrllrlllllrll case09llrllrrlrllrlllllrlr

theorem case09llrllrrlrllrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) 2 20375) :=
  EmptyBox.join 28 56128 case09llrllrrlrllrlllllrl case09llrllrrlrllrlllllrr

theorem case09llrllrrlrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) 5 12431) :=
  EmptyBox.join 2 20375 case09llrllrrlrllrllllll case09llrllrrlrllrlllllr

theorem case09llrllrrlrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) 29 70108) :=
  EmptyBox.join 5 12431 case09llrllrrlrllrlllll case09llrllrrlrllrllllr

theorem case09llrllrrlrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) 20 4690) :=
  EmptyBox.join 29 70108 case09llrllrrlrllrllll case09llrllrrlrllrlllr

theorem case09llrllrrlrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) 5 14375) :=
  EmptyBox.join 20 4690 case09llrllrrlrllrlll case09llrllrrlrllrllr

theorem case09llrllrrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) 19 14598) :=
  EmptyBox.join 5 14375 case09llrllrrlrllrll case09llrllrrlrllrlr

theorem case09llrllrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) 4 6322) :=
  EmptyBox.join 19 14598 case09llrllrrlrllrl case09llrllrrlrllrr

theorem case09llrllrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 28 77712) :=
  EmptyBox.join 4 6322 case09llrllrrlrlll case09llrllrrlrllr

theorem case09llrllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) :=
  EmptyBox.join 28 77712 case09llrllrrlrll case09llrllrrlrlr

theorem case09llrllrrlrrllllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 19 9460) 29 67525) 28 65728) :=
  EmptyBox.join 5 12431 case09llrllrrlrrlllllllll case09llrllrrlrrllllllllr

theorem case09llrllrrlrrlllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 19 9460) 29 67525) :=
  EmptyBox.join 28 65728 case09llrllrrlrrllllllll case09llrllrrlrrlllllllr

theorem case09llrllrrlrrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 19 9460) :=
  EmptyBox.join 29 67525 case09llrllrrlrrlllllll case09llrllrrlrrllllllr

theorem case09llrllrrlrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) :=
  EmptyBox.join 19 9460 case09llrllrrlrrllllll case09llrllrrlrrlllllr

theorem case09llrllrrlrrllllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) 19 7723) :=
  EmptyBox.join 3 14884 case09llrllrrlrrllllrllllll case09llrllrrlrrllllrlllllr

theorem case09llrllrrlrrllllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) :=
  EmptyBox.join 19 7723 case09llrllrrlrrllllrlllll case09llrllrrlrrllllrllllr

theorem case09llrllrrlrrllllrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) 28 49596) 19 8471) 29 56904) :=
  EmptyBox.join 2 21589 case09llrllrrlrrllllrlllrllrl case09llrllrrlrrllllrlllrllrr

theorem case09llrllrrlrrllllrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) 28 49596) 19 8471) :=
  EmptyBox.join 29 56904 case09llrllrrlrrllllrlllrlll case09llrllrrlrrllllrlllrllr

theorem case09llrllrrlrrllllrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) 28 49596) :=
  EmptyBox.join 19 8471 case09llrllrrlrrllllrlllrll case09llrllrrlrrllllrlllrlr

theorem case09llrllrrlrrllllrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) 4 12431) :=
  EmptyBox.join 28 49596 case09llrllrrlrrllllrlllrl case09llrllrrlrrllllrlllrr

theorem case09llrllrrlrrllllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 20 4946) :=
  EmptyBox.join 4 12431 case09llrllrrlrrllllrllll case09llrllrrlrrllllrlllr

theorem case09llrllrrlrrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) :=
  EmptyBox.join 20 4946 case09llrllrrlrrllllrlll case09llrllrrlrrllllrllr

theorem case09llrllrrlrrllllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 28 53220) 19 10144) :=
  EmptyBox.join 2 21981 case09llrllrrlrrllllrlrlll case09llrllrrlrrllllrlrllr

theorem case09llrllrrlrrllllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) 28 53220) :=
  EmptyBox.join 19 10144 case09llrllrrlrrllllrlrll case09llrllrrlrrllllrlrlr

theorem case09llrllrrlrrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) 5 12539) :=
  EmptyBox.join 28 53220 case09llrllrrlrrllllrlrl case09llrllrrlrrllllrlrr

theorem case09llrllrrlrrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) 29 68110) :=
  EmptyBox.join 5 12539 case09llrllrrlrrllllrll case09llrllrrlrrllllrlr

theorem case09llrllrrlrrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) 2 20375) :=
  EmptyBox.join 29 68110 case09llrllrrlrrllllrl case09llrllrrlrrllllrr

theorem case09llrllrrlrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) :=
  EmptyBox.join 2 20375 case09llrllrrlrrlllll case09llrllrrlrrllllr

theorem case09llrllrrlrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) 4 14375) :=
  EmptyBox.join 4 16320 case09llrllrrlrrlllrl case09llrllrrlrrlllrr

theorem case09llrllrrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) 20 7293) :=
  EmptyBox.join 4 14375 case09llrllrrlrrllll case09llrllrrlrrlllr

theorem case09llrllrrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 76688) :=
  EmptyBox.join 20 7293 case09llrllrrlrrlll case09llrllrrlrrllr

theorem case09llrllrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) :=
  EmptyBox.join 29 76688 case09llrllrrlrrll case09llrllrrlrrlr

theorem case09llrllrrlrrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 79127) 4 15653) 28 65132) 19 14613) 20 7126) :=
  EmptyBox.join 2 20375 case09llrllrrlrrrllllll case09llrllrrlrrrlllllr

theorem case09llrllrrlrrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 79127) 4 15653) 28 65132) 19 14613) :=
  EmptyBox.join 20 7126 case09llrllrrlrrrlllll case09llrllrrlrrrllllr

theorem case09llrllrrlrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 79127) 4 15653) 28 65132) :=
  EmptyBox.join 19 14613 case09llrllrrlrrrllll case09llrllrrlrrrlllr

theorem case09llrllrrlrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 79127) 4 15653) :=
  EmptyBox.join 28 65132 case09llrllrrlrrrlll case09llrllrrlrrrllr

theorem case09llrllrrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) 29 79127) :=
  EmptyBox.join 4 15653 case09llrllrrlrrrll case09llrllrrlrrrlr

theorem case09llrllrrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) 5 14375) :=
  EmptyBox.join 29 79127 case09llrllrrlrrrl case09llrllrrlrrrr

theorem case09llrllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) 4 11023) :=
  EmptyBox.join 5 14375 case09llrllrrlrrl case09llrllrrlrrr

theorem case09llrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) 3 13298) :=
  EmptyBox.join 4 11023 case09llrllrrlrl case09llrllrrlrr

theorem case09llrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) 29 91609) :=
  EmptyBox.join 3 13298 case09llrllrrll case09llrllrrlr

theorem case09llrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) 29 48790) :=
  EmptyBox.join 29 91609 case09llrllrrl case09llrllrrr

theorem case09llrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) 5 11023) :=
  EmptyBox.join 29 48790 case09llrllrl case09llrllrr

theorem case09llrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 20 11187) :=
  EmptyBox.join 5 11023 case09llrlll case09llrllr

theorem case09llrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) :=
  EmptyBox.join 20 11187 case09llrll case09llrlr

theorem case09llrrlllllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 77736) 2 27256) 28 72438) :=
  EmptyBox.join 5 3708 case09llrrllllllllll case09llrrlllllllllr

theorem case09llrrllllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 77736) 2 27256) :=
  EmptyBox.join 28 72438 case09llrrlllllllll case09llrrllllllllr

theorem case09llrrlllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 77736) :=
  EmptyBox.join 2 27256 case09llrrllllllll case09llrrlllllllr

theorem case09llrrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) :=
  EmptyBox.join 29 77736 case09llrrlllllll case09llrrllllllr

theorem case09llrrlllllrlrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 28 66313) 19 7820) 5 8362) 20 3117) 25 16387) :=
  EmptyBox.join 2 25683 case09llrrlllllrlrlllllll case09llrrlllllrlrllllllr

theorem case09llrrlllllrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 28 66313) 19 7820) 5 8362) 20 3117) :=
  EmptyBox.join 25 16387 case09llrrlllllrlrllllll case09llrrlllllrlrlllllr

theorem case09llrrlllllrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 28 66313) 19 7820) 5 8362) :=
  EmptyBox.join 20 3117 case09llrrlllllrlrlllll case09llrrlllllrlrllllr

theorem case09llrrlllllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 28 66313) 19 7820) :=
  EmptyBox.join 5 8362 case09llrrlllllrlrllll case09llrrlllllrlrlllr

theorem case09llrrlllllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 28 66313) :=
  EmptyBox.join 19 7820 case09llrrlllllrlrlll case09llrrlllllrlrllr

theorem case09llrrlllllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) :=
  EmptyBox.join 28 66313 case09llrrlllllrlrll case09llrrlllllrlrlr

theorem case09llrrlllllrlrrllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) 29 45884) 4 4985) 29 68698) 20 1450) 3 11746) :=
  EmptyBox.join 2 30034 case09llrrlllllrlrrllrrlrrl case09llrrlllllrlrrllrrlrrr

theorem case09llrrlllllrlrrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) 29 45884) 4 4985) 29 68698) 20 1450) :=
  EmptyBox.join 3 11746 case09llrrlllllrlrrllrrlrl case09llrrlllllrlrrllrrlrr

theorem case09llrrlllllrlrrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) 29 45884) 4 4985) 29 68698) :=
  EmptyBox.join 20 1450 case09llrrlllllrlrrllrrll case09llrrlllllrlrrllrrlr

theorem case09llrrlllllrlrrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) 29 45884) 4 4985) :=
  EmptyBox.join 29 68698 case09llrrlllllrlrrllrrl case09llrrlllllrlrrllrrr

theorem case09llrrlllllrlrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) 29 45884) :=
  EmptyBox.join 4 4985 case09llrrlllllrlrrllrl case09llrrlllllrlrrllrr

theorem case09llrrlllllrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) 20 3524) :=
  EmptyBox.join 29 45884 case09llrrlllllrlrrlll case09llrrlllllrlrrllr

theorem case09llrrlllllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) 5 9078) :=
  EmptyBox.join 20 3524 case09llrrlllllrlrrll case09llrrlllllrlrrlr

theorem case09llrrlllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) 2 28018) :=
  EmptyBox.join 5 9078 case09llrrlllllrlrrl case09llrrlllllrlrrr

theorem case09llrrlllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) 4 3041) :=
  EmptyBox.join 2 28018 case09llrrlllllrlrl case09llrrlllllrlrr

theorem case09llrrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) 29 78369) :=
  EmptyBox.join 4 3041 case09llrrlllllrll case09llrrlllllrlr

theorem case09llrrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) 5 6393) :=
  EmptyBox.join 29 78369 case09llrrlllllrl case09llrrlllllrr

theorem case09llrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 4862) :=
  EmptyBox.join 5 6393 case09llrrllllll case09llrrlllllr

theorem case09llrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) :=
  EmptyBox.join 20 4862 case09llrrlllll case09llrrllllr

theorem case09llrrlllrllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 11 23109) 5 9078) 19 5555) :=
  EmptyBox.join 3 13494 case09llrrlllrllrllllll case09llrrlllrllrlllllr

theorem case09llrrlllrllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 11 23109) 5 9078) :=
  EmptyBox.join 19 5555 case09llrrlllrllrlllll case09llrrlllrllrllllr

theorem case09llrrlllrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 11 23109) :=
  EmptyBox.join 5 9078 case09llrrlllrllrllll case09llrrlllrllrlllr

theorem case09llrrlllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) :=
  EmptyBox.join 11 23109 case09llrrlllrllrlll case09llrrlllrllrllr

theorem case09llrrlllrllrlrrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 29 27689) 29 42054) 2 24941) 20 4330) :=
  EmptyBox.join 3 12393 case09llrrlllrllrlrrlrrlll case09llrrlllrllrlrrlrrllr

theorem case09llrrlllrllrlrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 29 27689) 29 42054) 2 24941) :=
  EmptyBox.join 20 4330 case09llrrlllrllrlrrlrrll case09llrrlllrllrlrrlrrlr

theorem case09llrrlllrllrlrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 29 27689) 29 42054) :=
  EmptyBox.join 2 24941 case09llrrlllrllrlrrlrrl case09llrrlllrllrlrrlrrr

theorem case09llrrlllrllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 29 27689) :=
  EmptyBox.join 29 42054 case09llrrlllrllrlrrlrl case09llrrlllrllrlrrlrr

theorem case09llrrlllrllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) :=
  EmptyBox.join 29 27689 case09llrrlllrllrlrrll case09llrrlllrllrlrrlr

theorem case09llrrlllrllrlrrrllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) 3 13494) 25 16386) 4 9644) 29 28011) 20 2238) :=
  EmptyBox.join 20 4029 case09llrrlllrllrlrrrllrlrrrl case09llrrlllrllrlrrrllrlrrrr

theorem case09llrrlllrllrlrrrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) 3 13494) 25 16386) 4 9644) 29 28011) :=
  EmptyBox.join 20 2238 case09llrrlllrllrlrrrllrlrrl case09llrrlllrllrlrrrllrlrrr

theorem case09llrrlllrllrlrrrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) 3 13494) 25 16386) 4 9644) :=
  EmptyBox.join 29 28011 case09llrrlllrllrlrrrllrlrl case09llrrlllrllrlrrrllrlrr

theorem case09llrrlllrllrlrrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) 3 13494) 25 16386) :=
  EmptyBox.join 4 9644 case09llrrlllrllrlrrrllrll case09llrrlllrllrlrrrllrlr

theorem case09llrrlllrllrlrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) 3 13494) :=
  EmptyBox.join 25 16386 case09llrrlllrllrlrrrllrl case09llrrlllrllrlrrrllrr

theorem case09llrrlllrllrlrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 19 7243) :=
  EmptyBox.join 3 13494 case09llrrlllrllrlrrrlll case09llrrlllrllrlrrrllr

theorem case09llrrlllrllrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) :=
  EmptyBox.join 19 7243 case09llrrlllrllrlrrrll case09llrrlllrllrlrrrlr

theorem case09llrrlllrllrlrrrrrrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) 25 16386) 3 12923) 28 45002) 19 6818) 5 10206) :=
  EmptyBox.join 3 14377 case09llrrlllrllrlrrrrrrrlrllrl case09llrrlllrllrlrrrrrrrlrllrr

theorem case09llrrlllrllrlrrrrrrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) 25 16386) 3 12923) 28 45002) 19 6818) :=
  EmptyBox.join 5 10206 case09llrrlllrllrlrrrrrrrlrlll case09llrrlllrllrlrrrrrrrlrllr

theorem case09llrrlllrllrlrrrrrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) 25 16386) 3 12923) 28 45002) :=
  EmptyBox.join 19 6818 case09llrrlllrllrlrrrrrrrlrll case09llrrlllrllrlrrrrrrrlrlr

theorem case09llrrlllrllrlrrrrrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) 25 16386) 3 12923) :=
  EmptyBox.join 28 45002 case09llrrlllrllrlrrrrrrrlrl case09llrrlllrllrlrrrrrrrlrr

theorem case09llrrlllrllrlrrrrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) 25 16386) :=
  EmptyBox.join 3 12923 case09llrrlllrllrlrrrrrrrll case09llrrlllrllrlrrrrrrrlr

theorem case09llrrlllrllrlrrrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) 4 9817) :=
  EmptyBox.join 25 16386 case09llrrlllrllrlrrrrrrrl case09llrrlllrllrlrrrrrrrr

theorem case09llrrlllrllrlrrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) 20 2424) :=
  EmptyBox.join 4 9817 case09llrrlllrllrlrrrrrrl case09llrrlllrllrlrrrrrrr

theorem case09llrrlllrllrlrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) 29 29680) :=
  EmptyBox.join 20 2424 case09llrrlllrllrlrrrrrl case09llrrlllrllrlrrrrrr

theorem case09llrrlllrllrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) 2 24941) :=
  EmptyBox.join 29 29680 case09llrrlllrllrlrrrrl case09llrrlllrllrlrrrrr

theorem case09llrrlllrllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) 5 9078) :=
  EmptyBox.join 2 24941 case09llrrlllrllrlrrrl case09llrrlllrllrlrrrr

theorem case09llrrlllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) 29 15950) :=
  EmptyBox.join 5 9078 case09llrrlllrllrlrrl case09llrrlllrllrlrrr

theorem case09llrrlllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) 4 8646) :=
  EmptyBox.join 29 15950 case09llrrlllrllrlrl case09llrrlllrllrlrr

theorem case09llrrlllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) 2 27256) :=
  EmptyBox.join 4 8646 case09llrrlllrllrll case09llrrlllrllrlr

theorem case09llrrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 5 6393) :=
  EmptyBox.join 2 27256 case09llrrlllrllrl case09llrrlllrllrr

theorem case09llrrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) :=
  EmptyBox.join 5 6393 case09llrrlllrlll case09llrrlllrllr

theorem case09llrrlllrlrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 25 16386) :=
  EmptyBox.join 4 8911 case09llrrlllrlrlrllllll case09llrrlllrlrlrlllllr

theorem case09llrrlllrlrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlllll case09llrrlllrlrlrllllr

theorem case09llrrlllrlrlrlllrllllllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) 5 7500) 28 53491) 4 7309) 2 25223) 20 1848) :=
  EmptyBox.join 5 8230 case09llrrlllrlrlrlllrllllllrlrrrl case09llrrlllrlrlrlllrllllllrlrrrr

theorem case09llrrlllrlrlrlllrllllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) 5 7500) 28 53491) 4 7309) 2 25223) :=
  EmptyBox.join 20 1848 case09llrrlllrlrlrlllrllllllrlrrl case09llrrlllrlrlrlllrllllllrlrrr

theorem case09llrrlllrlrlrlllrllllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) 5 7500) 28 53491) 4 7309) :=
  EmptyBox.join 2 25223 case09llrrlllrlrlrlllrllllllrlrl case09llrrlllrlrlrlllrllllllrlrr

theorem case09llrrlllrlrlrlllrllllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) 5 7500) 28 53491) :=
  EmptyBox.join 4 7309 case09llrrlllrlrlrlllrllllllrll case09llrrlllrlrlrlllrllllllrlr

theorem case09llrrlllrlrlrlllrllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) 5 7500) :=
  EmptyBox.join 28 53491 case09llrrlllrlrlrlllrllllllrl case09llrrlllrlrlrlllrllllllrr

theorem case09llrrlllrlrlrlllrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 25 16386) :=
  EmptyBox.join 5 7500 case09llrrlllrlrlrlllrlllllll case09llrrlllrlrlrlllrllllllr

theorem case09llrrlllrlrlrlllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlllrllllll case09llrrlllrlrlrlllrlllllr

theorem case09llrrlllrlrlrlllrllllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 29 62549) 25 16386) 4 7210) 20 1342) 28 51720) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlllrllllrllrrll case09llrrlllrlrlrlllrllllrllrrlr

theorem case09llrrlllrlrlrlllrllllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 29 62549) 25 16386) 4 7210) 20 1342) :=
  EmptyBox.join 28 51720 case09llrrlllrlrlrlllrllllrllrrl case09llrrlllrlrlrlllrllllrllrrr

theorem case09llrrlllrlrlrlllrllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 29 62549) 25 16386) 4 7210) :=
  EmptyBox.join 20 1342 case09llrrlllrlrlrlllrllllrllrl case09llrrlllrlrlrlllrllllrllrr

theorem case09llrrlllrlrlrlllrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 29 62549) 25 16386) :=
  EmptyBox.join 4 7210 case09llrrlllrlrlrlllrllllrlll case09llrrlllrlrlrlllrllllrllr

theorem case09llrrlllrlrlrlllrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) 29 62549) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlllrllllrll case09llrrlllrlrlrlllrllllrlr

theorem case09llrrlllrlrlrlllrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) 3 15076) :=
  EmptyBox.join 29 62549 case09llrrlllrlrlrlllrllllrl case09llrrlllrlrlrlllrllllrr

theorem case09llrrlllrlrlrlllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 3244) :=
  EmptyBox.join 3 15076 case09llrrlllrlrlrlllrlllll case09llrrlllrlrlrlllrllllr

theorem case09llrrlllrlrlrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) :=
  EmptyBox.join 20 3244 case09llrrlllrlrlrlllrllll case09llrrlllrlrlrlllrlllr

theorem case09llrrlllrlrlrlllrllrrlllllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) 3 14843) 29 62662) 2 24941) 20 2300) 5 7664) :=
  EmptyBox.join 4 8861 case09llrrlllrlrlrlllrllrrlllllrrrl case09llrrlllrlrlrlllrllrrlllllrrrr

theorem case09llrrlllrlrlrlllrllrrlllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) 3 14843) 29 62662) 2 24941) 20 2300) :=
  EmptyBox.join 5 7664 case09llrrlllrlrlrlllrllrrlllllrrl case09llrrlllrlrlrlllrllrrlllllrrr

theorem case09llrrlllrlrlrlllrllrrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) 3 14843) 29 62662) 2 24941) :=
  EmptyBox.join 20 2300 case09llrrlllrlrlrlllrllrrlllllrl case09llrrlllrlrlrlllrllrrlllllrr

theorem case09llrrlllrlrlrlllrllrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) 3 14843) 29 62662) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlllrllrrllllll case09llrrlllrlrlrlllrllrrlllllr

theorem case09llrrlllrlrlrlllrllrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) 3 14843) :=
  EmptyBox.join 29 62662 case09llrrlllrlrlrlllrllrrlllll case09llrrlllrlrlrlllrllrrllllr

theorem case09llrrlllrlrlrlllrllrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 20 3540) :=
  EmptyBox.join 3 14843 case09llrrlllrlrlrlllrllrrllll case09llrrlllrlrlrlllrllrrlllr

theorem case09llrrlllrlrlrlllrllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) :=
  EmptyBox.join 20 3540 case09llrrlllrlrlrlllrllrrlll case09llrrlllrlrlrlllrllrrllr

theorem case09llrrlllrlrlrlllrllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) 29 62095) :=
  EmptyBox.join 3 14708 case09llrrlllrlrlrlllrllrrlrll case09llrrlllrlrlrlllrllrrlrlr

theorem case09llrrlllrlrlrlllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) 4 9517) :=
  EmptyBox.join 29 62095 case09llrrlllrlrlrlllrllrrlrl case09llrrlllrlrlrlllrllrrlrr

theorem case09llrrlllrlrlrlllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) 25 16386) :=
  EmptyBox.join 4 9517 case09llrrlllrlrlrlllrllrrll case09llrrlllrlrlrlllrllrrlr

theorem case09llrrlllrlrlrlllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) 20 1657) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlllrllrrl case09llrrlllrlrlrlllrllrrr

theorem case09llrrlllrlrlrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) 4 8338) :=
  EmptyBox.join 20 1657 case09llrrlllrlrlrlllrllrl case09llrrlllrlrlrlllrllrr

theorem case09llrrlllrlrlrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) 19 7355) :=
  EmptyBox.join 4 8338 case09llrrlllrlrlrlllrlll case09llrrlllrlrlrlllrllr

theorem case09llrrlllrlrlrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) 29 66843) :=
  EmptyBox.join 19 7355 case09llrrlllrlrlrlllrll case09llrrlllrlrlrlllrlr

theorem case09llrrlllrlrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) 3 13494) :=
  EmptyBox.join 29 66843 case09llrrlllrlrlrlllrl case09llrrlllrlrlrlllrr

theorem case09llrrlllrlrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 20 4457) :=
  EmptyBox.join 3 13494 case09llrrlllrlrlrllll case09llrrlllrlrlrlllr

theorem case09llrrlllrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) :=
  EmptyBox.join 20 4457 case09llrrlllrlrlrlll case09llrrlllrlrlrllr

theorem case09llrrlllrlrlrlrlrllllllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 2 25431) 29 63304) 20 1971) 5 9963) 4 7950) :=
  EmptyBox.join 4 8580 case09llrrlllrlrlrlrlrllllllrlrlrl case09llrrlllrlrlrlrlrllllllrlrlrr

theorem case09llrrlllrlrlrlrlrllllllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 2 25431) 29 63304) 20 1971) 5 9963) :=
  EmptyBox.join 4 7950 case09llrrlllrlrlrlrlrllllllrlrll case09llrrlllrlrlrlrlrllllllrlrlr

theorem case09llrrlllrlrlrlrlrllllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 2 25431) 29 63304) 20 1971) :=
  EmptyBox.join 5 9963 case09llrrlllrlrlrlrlrllllllrlrl case09llrrlllrlrlrlrlrllllllrlrr

theorem case09llrrlllrlrlrlrlrllllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 2 25431) 29 63304) :=
  EmptyBox.join 20 1971 case09llrrlllrlrlrlrlrllllllrll case09llrrlllrlrlrlrlrllllllrlr

theorem case09llrrlllrlrlrlrlrllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 2 25431) :=
  EmptyBox.join 29 63304 case09llrrlllrlrlrlrlrllllllrl case09llrrlllrlrlrlrlrllllllrr

theorem case09llrrlllrlrlrlrlrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) :=
  EmptyBox.join 2 25431 case09llrrlllrlrlrlrlrlllllll case09llrrlllrlrlrlrlrllllllr

theorem case09llrrlllrlrlrlrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrlrllllll case09llrrlllrlrlrlrlrlllllr

theorem case09llrrlllrlrlrlrlrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) :=
  EmptyBox.join 5 9928 case09llrrlllrlrlrlrlrllllrlll case09llrrlllrlrlrlrlrllllrllr

theorem case09llrrlllrlrlrlrlrllllrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1552) :=
  EmptyBox.join 2 24305 case09llrrlllrlrlrlrlrllllrlrlllrl case09llrrlllrlrlrlrlrllllrlrlllrr

theorem case09llrrlllrlrlrlrlrllllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) :=
  EmptyBox.join 20 1552 case09llrrlllrlrlrlrlrllllrlrllll case09llrrlllrlrlrlrlrllllrlrlllr

theorem case09llrrlllrlrlrlrlrllllrlrllrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1684) 2 24346) 19 5906) 5 10383) 1 25442) :=
  EmptyBox.join 4 8581 case09llrrlllrlrlrlrlrllllrlrllrrrlrll case09llrrlllrlrlrlrlrllllrlrllrrrlrlr

theorem case09llrrlllrlrlrlrlrllllrlrllrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1684) 2 24346) 19 5906) 5 10383) :=
  EmptyBox.join 1 25442 case09llrrlllrlrlrlrlrllllrlrllrrrlrl case09llrrlllrlrlrlrlrllllrlrllrrrlrr

theorem case09llrrlllrlrlrlrlrllllrlrllrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1684) 2 24346) 19 5906) :=
  EmptyBox.join 5 10383 case09llrrlllrlrlrlrlrllllrlrllrrrll case09llrrlllrlrlrlrlrllllrlrllrrrlr

theorem case09llrrlllrlrlrlrlrllllrlrllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1684) 2 24346) :=
  EmptyBox.join 19 5906 case09llrrlllrlrlrlrlrllllrlrllrrrl case09llrrlllrlrlrlrlrllllrlrllrrrr

theorem case09llrrlllrlrlrlrlrllllrlrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) 20 1684) :=
  EmptyBox.join 2 24346 case09llrrlllrlrlrlrlrllllrlrllrrl case09llrrlllrlrlrlrlrllllrlrllrrr

theorem case09llrrlllrlrlrlrlrllllrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) 5 9841) :=
  EmptyBox.join 20 1684 case09llrrlllrlrlrlrlrllllrlrllrl case09llrrlllrlrlrlrlrllllrlrllrr

theorem case09llrrlllrlrlrlrlrllllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 63138) :=
  EmptyBox.join 5 9841 case09llrrlllrlrlrlrlrllllrlrlll case09llrrlllrlrlrlrlrllllrlrllr

theorem case09llrrlllrlrlrlrlrllllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) :=
  EmptyBox.join 29 63138 case09llrrlllrlrlrlrlrllllrlrll case09llrrlllrlrlrlrlrllllrlrlr

theorem case09llrrlllrlrlrlrlrllllrlrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 62275) 5 9963) 28 40111) 19 3498) 19 6377) :=
  EmptyBox.join 2 26239 case09llrrlllrlrlrlrlrllllrlrrlrlrll case09llrrlllrlrlrlrlrllllrlrrlrlrlr

theorem case09llrrlllrlrlrlrlrllllrlrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 62275) 5 9963) 28 40111) 19 3498) :=
  EmptyBox.join 19 6377 case09llrrlllrlrlrlrlrllllrlrrlrlrl case09llrrlllrlrlrlrlrllllrlrrlrlrr

theorem case09llrrlllrlrlrlrlrllllrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 62275) 5 9963) 28 40111) :=
  EmptyBox.join 19 3498 case09llrrlllrlrlrlrlrllllrlrrlrll case09llrrlllrlrlrlrlrllllrlrrlrlr

theorem case09llrrlllrlrlrlrlrllllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 62275) 5 9963) :=
  EmptyBox.join 28 40111 case09llrrlllrlrlrlrlrllllrlrrlrl case09llrrlllrlrlrlrlrllllrlrrlrr

theorem case09llrrlllrlrlrlrlrllllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) 29 62275) :=
  EmptyBox.join 5 9963 case09llrrlllrlrlrlrlrllllrlrrll case09llrrlllrlrlrlrlrllllrlrrlr

theorem case09llrrlllrlrlrlrlrllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) 2 25264) :=
  EmptyBox.join 29 62275 case09llrrlllrlrlrlrlrllllrlrrl case09llrrlllrlrlrlrlrllllrlrrr

theorem case09llrrlllrlrlrlrlrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) 4 7895) :=
  EmptyBox.join 2 25264 case09llrrlllrlrlrlrlrllllrlrl case09llrrlllrlrlrlrlrllllrlrr

theorem case09llrrlllrlrlrlrlrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) 25 16386) :=
  EmptyBox.join 4 7895 case09llrrlllrlrlrlrlrllllrll case09llrrlllrlrlrlrlrllllrlr

theorem case09llrrlllrlrlrlrlrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) 3 14498) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrlrllllrl case09llrrlllrlrlrlrlrllllrr

theorem case09llrrlllrlrlrlrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) 28 55753) :=
  EmptyBox.join 3 14498 case09llrrlllrlrlrlrlrlllll case09llrrlllrlrlrlrlrllllr

theorem case09llrrlllrlrlrlrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) 20 3905) :=
  EmptyBox.join 28 55753 case09llrrlllrlrlrlrlrllll case09llrrlllrlrlrlrlrlllr

theorem case09llrrlllrlrlrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) 29 70209) :=
  EmptyBox.join 20 3905 case09llrrlllrlrlrlrlrlll case09llrrlllrlrlrlrlrllr

theorem case09llrrlllrlrlrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) 19 8588) :=
  EmptyBox.join 29 70209 case09llrrlllrlrlrlrlrll case09llrrlllrlrlrlrlrlr

theorem case09llrrlllrlrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 11893) :=
  EmptyBox.join 19 8588 case09llrrlllrlrlrlrlrl case09llrrlllrlrlrlrlrr

theorem case09llrrlllrlrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) :=
  EmptyBox.join 3 11893 case09llrrlllrlrlrlrll case09llrrlllrlrlrlrlr

theorem case09llrrlllrlrlrlrrlrlllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) 11 20294) 4 10026) 3 11645) 29 61394) 3 12717) :=
  EmptyBox.join 2 26307 case09llrrlllrlrlrlrrlrlllrllrrlrl case09llrrlllrlrlrlrrlrlllrllrrlrr

theorem case09llrrlllrlrlrlrrlrlllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) 11 20294) 4 10026) 3 11645) 29 61394) :=
  EmptyBox.join 3 12717 case09llrrlllrlrlrlrrlrlllrllrrll case09llrrlllrlrlrlrrlrlllrllrrlr

theorem case09llrrlllrlrlrlrrlrlllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) 11 20294) 4 10026) 3 11645) :=
  EmptyBox.join 29 61394 case09llrrlllrlrlrlrrlrlllrllrrl case09llrrlllrlrlrlrrlrlllrllrrr

theorem case09llrrlllrlrlrlrrlrlllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) 11 20294) 4 10026) :=
  EmptyBox.join 3 11645 case09llrrlllrlrlrlrrlrlllrllrl case09llrrlllrlrlrlrrlrlllrllrr

theorem case09llrrlllrlrlrlrrlrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) 11 20294) :=
  EmptyBox.join 4 10026 case09llrrlllrlrlrlrrlrlllrlll case09llrrlllrlrlrlrrlrlllrllr

theorem case09llrrlllrlrlrlrrlrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) 25 16386) :=
  EmptyBox.join 11 20294 case09llrrlllrlrlrlrrlrlllrll case09llrrlllrlrlrlrrlrlllrlr

theorem case09llrrlllrlrlrlrrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) 2 25332) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrlrlllrl case09llrrlllrlrlrlrrlrlllrr

theorem case09llrrlllrlrlrlrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) 19 9241) :=
  EmptyBox.join 2 25332 case09llrrlllrlrlrlrrlrllll case09llrrlllrlrlrlrrlrlllr

theorem case09llrrlllrlrlrlrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) 20 4469) :=
  EmptyBox.join 19 9241 case09llrrlllrlrlrlrrlrlll case09llrrlllrlrlrlrrlrllr

theorem case09llrrlllrlrlrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) 29 66748) :=
  EmptyBox.join 20 4469 case09llrrlllrlrlrlrrlrll case09llrrlllrlrlrlrrlrlr

theorem case09llrrlllrlrlrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 3 10766) :=
  EmptyBox.join 29 66748 case09llrrlllrlrlrlrrlrl case09llrrlllrlrlrlrrlrr

theorem case09llrrlllrlrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) :=
  EmptyBox.join 3 10766 case09llrrlllrlrlrlrrll case09llrrlllrlrlrlrrlr

theorem case09llrrlllrlrlrlrrrlllrlllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) :=
  EmptyBox.join 3 14153 case09llrrlllrlrlrlrrrlllrllllllll case09llrrlllrlrlrlrrrlllrlllllllr

theorem case09llrrlllrlrlrlrrrlllrllllllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) 20 3549) 5 10416) 20 2337) :=
  EmptyBox.join 4 9451 case09llrrlllrlrlrlrrrlllrllllllrrllrl case09llrrlllrlrlrlrrrlllrllllllrrllrr

theorem case09llrrlllrlrlrlrrrlllrllllllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) 20 3549) 5 10416) :=
  EmptyBox.join 20 2337 case09llrrlllrlrlrlrrrlllrllllllrrlll case09llrrlllrlrlrlrrrlllrllllllrrllr

theorem case09llrrlllrlrlrlrrrlllrllllllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) 20 3549) 5 10416) 1 27376) :=
  EmptyBox.join 5 10706 case09llrrlllrlrlrlrrrlllrllllllrrlrll case09llrrlllrlrlrlrrrlllrllllllrrlrlr

theorem case09llrrlllrlrlrlrrrlllrllllllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) 20 3549) 5 10416) :=
  EmptyBox.join 1 27376 case09llrrlllrlrlrlrrrlllrllllllrrlrl case09llrrlllrlrlrlrrrlllrllllllrrlrr

theorem case09llrrlllrlrlrlrrrlllrllllllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) 20 3549) :=
  EmptyBox.join 5 10416 case09llrrlllrlrlrlrrrlllrllllllrrll case09llrrlllrlrlrlrrrlllrllllllrrlr

theorem case09llrrlllrlrlrlrrrlllrllllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) 2 24515) :=
  EmptyBox.join 20 3549 case09llrrlllrlrlrlrrrlllrllllllrrl case09llrrlllrlrlrlrrrlllrllllllrrr

theorem case09llrrlllrlrlrlrrrlllrllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) 5 9880) :=
  EmptyBox.join 2 24515 case09llrrlllrlrlrlrrrlllrllllllrl case09llrrlllrlrlrlrrrlllrllllllrr

theorem case09llrrlllrlrlrlrrrlllrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 61789) :=
  EmptyBox.join 5 9880 case09llrrlllrlrlrlrrrlllrlllllll case09llrrlllrlrlrlrrrlllrllllllr

theorem case09llrrlllrlrlrlrrrlllrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) :=
  EmptyBox.join 29 61789 case09llrrlllrlrlrlrrrlllrllllll case09llrrlllrlrlrlrrrlllrlllllr

theorem case09llrrlllrlrlrlrrrlllrllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 62370) 5 10007) 20 2606) :=
  EmptyBox.join 2 26281 case09llrrlllrlrlrlrrrlllrllllrllrl case09llrrlllrlrlrlrrrlllrllllrllrr

theorem case09llrrlllrlrlrlrrrlllrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 62370) 5 10007) :=
  EmptyBox.join 20 2606 case09llrrlllrlrlrlrrrlllrllllrlll case09llrrlllrlrlrlrrrlllrllllrllr

theorem case09llrrlllrlrlrlrrrlllrllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 62370) 5 10007) 20 2536) :=
  EmptyBox.join 2 26297 case09llrrlllrlrlrlrrrlllrllllrlrrl case09llrrlllrlrlrlrrrlllrllllrlrrr

theorem case09llrrlllrlrlrlrrrlllrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 62370) 5 10007) :=
  EmptyBox.join 20 2536 case09llrrlllrlrlrlrrrlllrllllrlrl case09llrrlllrlrlrlrrrlllrllllrlrr

theorem case09llrrlllrlrlrlrrrlllrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) 29 62370) :=
  EmptyBox.join 5 10007 case09llrrlllrlrlrlrrrlllrllllrll case09llrrlllrlrlrlrrrlllrllllrlr

theorem case09llrrlllrlrlrlrrrlllrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) 2 25420) :=
  EmptyBox.join 29 62370 case09llrrlllrlrlrlrrrlllrllllrl case09llrrlllrlrlrlrrrlllrllllrr

theorem case09llrrlllrlrlrlrrrlllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) 25 16386) :=
  EmptyBox.join 2 25420 case09llrrlllrlrlrlrrrlllrlllll case09llrrlllrlrlrlrrrlllrllllr

theorem case09llrrlllrlrlrlrrrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7119) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrlllrllll case09llrrlllrlrlrlrrrlllrlllr

theorem case09llrrlllrlrlrlrrrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) :=
  EmptyBox.join 19 7119 case09llrrlllrlrlrlrrrlllrlll case09llrrlllrlrlrlrrrlllrllr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 2513) 4 10668) 20 3599) 2 24031) 1 27935) :=
  EmptyBox.join 3 13873 case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlrll case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlrlr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 2513) 4 10668) 20 3599) 2 24031) :=
  EmptyBox.join 1 27935 case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlrl case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 2513) 4 10668) 20 3599) :=
  EmptyBox.join 2 24031 case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrll case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrlr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 2513) 4 10668) :=
  EmptyBox.join 20 3599 case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrl case09llrrlllrlrlrlrrrlllrlrllllrlrrlrrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 2513) :=
  EmptyBox.join 4 10668 case09llrrlllrlrlrlrrrlllrlrllllrlrrlrl case09llrrlllrlrlrlrrrlllrlrllllrlrrlrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) :=
  EmptyBox.join 20 2513 case09llrrlllrlrlrlrrrlllrlrllllrlrrll case09llrrlllrlrlrlrrrlllrlrllllrlrrlr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) 20 3528) :=
  EmptyBox.join 2 23969 case09llrrlllrlrlrlrrrlllrlrllllrlrrrll case09llrrlllrlrlrlrrrlllrlrllllrlrrrlr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) 3 14163) :=
  EmptyBox.join 20 3528 case09llrrlllrlrlrlrrrlllrlrllllrlrrrl case09llrrlllrlrlrlrrrlllrlrllllrlrrrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) 5 9530) :=
  EmptyBox.join 3 14163 case09llrrlllrlrlrlrrrlllrlrllllrlrrl case09llrrlllrlrlrlrrrlllrlrllllrlrrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) 4 10411) :=
  EmptyBox.join 5 9530 case09llrrlllrlrlrlrrrlllrlrllllrlrl case09llrrlllrlrlrlrrrlllrlrllllrlrr

theorem case09llrrlllrlrlrlrrrlllrlrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) 25 16386) :=
  EmptyBox.join 4 10411 case09llrrlllrlrlrlrrrlllrlrllllrll case09llrrlllrlrlrlrrrlllrlrllllrlr

theorem case09llrrlllrlrlrlrrrlllrlrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10250) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrlllrlrllllrl case09llrrlllrlrlrlrrrlllrlrllllrr

theorem case09llrrlllrlrlrlrrrlllrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) :=
  EmptyBox.join 25 10250 case09llrrlllrlrlrlrrrlllrlrlllll case09llrrlllrlrlrlrrrlllrlrllllr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 2 24237) 5 10520) 20 2540) 20 3482) :=
  EmptyBox.join 3 14101 case09llrrlllrlrlrlrrrlllrlrlllrrllrlrll case09llrrlllrlrlrlrrrlllrlrlllrrllrlrlr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 2 24237) 5 10520) 20 2540) :=
  EmptyBox.join 20 3482 case09llrrlllrlrlrlrrrlllrlrlllrrllrlrl case09llrrlllrlrlrlrrrlllrlrlllrrllrlrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 2 24237) 5 10520) :=
  EmptyBox.join 20 2540 case09llrrlllrlrlrlrrrlllrlrlllrrllrll case09llrrlllrlrlrlrrrlllrlrlllrrllrlr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 2 24237) :=
  EmptyBox.join 5 10520 case09llrrlllrlrlrlrrrlllrlrlllrrllrl case09llrrlllrlrlrlrrrlllrlrlllrrllrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) :=
  EmptyBox.join 2 24237 case09llrrlllrlrlrlrrrlllrlrlllrrlll case09llrrlllrlrlrlrrrlllrlrlllrrllr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 3 14159) 2 24167) 20 2696) :=
  EmptyBox.join 5 10527 case09llrrlllrlrlrlrrrlllrlrlllrrlrlrrl case09llrrlllrlrlrlrrrlllrlrlllrrlrlrrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 3 14159) 2 24167) :=
  EmptyBox.join 20 2696 case09llrrlllrlrlrlrrrlllrlrlllrrlrlrl case09llrrlllrlrlrlrrrlllrlrlllrrlrlrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 3 14159) :=
  EmptyBox.join 2 24167 case09llrrlllrlrlrlrrrlllrlrlllrrlrll case09llrrlllrlrlrlrrrlllrlrlllrrlrlr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 3 14159) 19 4128) :=
  EmptyBox.join 2 24129 case09llrrlllrlrlrlrrrlllrlrlllrrlrrrl case09llrrlllrlrlrlrrrlllrlrlllrrlrrrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) 3 14159) :=
  EmptyBox.join 19 4128 case09llrrlllrlrlrlrrrlllrlrlllrrlrrl case09llrrlllrlrlrlrrrlllrlrlllrrlrrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) 4 10411) :=
  EmptyBox.join 3 14159 case09llrrlllrlrlrlrrrlllrlrlllrrlrl case09llrrlllrlrlrlrrrlllrlrlllrrlrr

theorem case09llrrlllrlrlrlrrrlllrlrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) 25 16386) :=
  EmptyBox.join 4 10411 case09llrrlllrlrlrlrrrlllrlrlllrrll case09llrrlllrlrlrlrrrlllrlrlllrrlr

theorem case09llrrlllrlrlrlrrrlllrlrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) 25 10133) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrlllrlrlllrrl case09llrrlllrlrlrlrrrlllrlrlllrrr

theorem case09llrrlllrlrlrlrrrlllrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) 5 10057) :=
  EmptyBox.join 25 10133 case09llrrlllrlrlrlrrrlllrlrlllrl case09llrrlllrlrlrlrrrlllrlrlllrr

theorem case09llrrlllrlrlrlrrrlllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61371) :=
  EmptyBox.join 5 10057 case09llrrlllrlrlrlrrrlllrlrllll case09llrrlllrlrlrlrrrlllrlrlllr

theorem case09llrrlllrlrlrlrrrlllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) :=
  EmptyBox.join 29 61371 case09llrrlllrlrlrlrrrlllrlrlll case09llrrlllrlrlrlrrrlllrlrllr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) :=
  EmptyBox.join 2 25913 case09llrrlllrlrlrlrrrlllrlrlrlrrlll case09llrrlllrlrlrlrrrlllrlrlrlrrllr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) 5 10536) 28 23336) 28 35722) 2 25471) 19 5077) :=
  EmptyBox.join 3 14198 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrllrl case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrllrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) 5 10536) 28 23336) 28 35722) 2 25471) :=
  EmptyBox.join 19 5077 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrlll case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrllr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) 5 10536) 28 23336) 28 35722) :=
  EmptyBox.join 2 25471 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrll case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrlr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) 5 10536) 28 23336) :=
  EmptyBox.join 28 35722 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrl case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) 5 10536) :=
  EmptyBox.join 28 23336 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrl case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) :=
  EmptyBox.join 5 10536 case09llrrlllrlrlrlrrrlllrlrlrlrrlrllll case09llrrlllrlrlrlrrrlllrlrlrlrrlrlllr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) 4 10433) :=
  EmptyBox.join 5 10538 case09llrrlllrlrlrlrrrlllrlrlrlrrlrllrl case09llrrlllrlrlrlrrrlllrlrlrlrrlrllrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) 2 26009) :=
  EmptyBox.join 4 10433 case09llrrlllrlrlrlrrrlllrlrlrlrrlrlll case09llrrlllrlrlrlrrrlllrlrlrlrrlrllr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) 1 27619) :=
  EmptyBox.join 2 26009 case09llrrlllrlrlrlrrrlllrlrlrlrrlrll case09llrrlllrlrlrlrrrlllrlrlrlrrlrlr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) 5 10023) :=
  EmptyBox.join 1 27619 case09llrrlllrlrlrlrrrlllrlrlrlrrlrl case09llrrlllrlrlrlrrrlllrlrlrlrrlrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) 25 16386) :=
  EmptyBox.join 5 10023 case09llrrlllrlrlrlrrrlllrlrlrlrrll case09llrrlllrlrlrlrrrlllrlrlrlrrlr

theorem case09llrrlllrlrlrlrrrlllrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) 25 10170) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrlllrlrlrlrrl case09llrrlllrlrlrlrrrlllrlrlrlrrr

theorem case09llrrlllrlrlrlrrrlllrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) 20 2632) :=
  EmptyBox.join 25 10170 case09llrrlllrlrlrlrrrlllrlrlrlrl case09llrrlllrlrlrlrrrlllrlrlrlrr

theorem case09llrrlllrlrlrlrrrlllrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) 29 61671) :=
  EmptyBox.join 20 2632 case09llrrlllrlrlrlrrrlllrlrlrll case09llrrlllrlrlrlrrrlllrlrlrlr

theorem case09llrrlllrlrlrlrrrlllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) 2 24941) :=
  EmptyBox.join 29 61671 case09llrrlllrlrlrlrrrlllrlrlrl case09llrrlllrlrlrlrrrlllrlrlrr

theorem case09llrrlllrlrlrlrrrlllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) 19 7467) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlrrrlllrlrll case09llrrlllrlrlrlrrrlllrlrlr

theorem case09llrrlllrlrlrlrrrlllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) 4 9967) :=
  EmptyBox.join 19 7467 case09llrrlllrlrlrlrrrlllrlrl case09llrrlllrlrlrlrrrlllrlrr

theorem case09llrrlllrlrlrlrrrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) 28 50819) :=
  EmptyBox.join 4 9967 case09llrrlllrlrlrlrrrlllrll case09llrrlllrlrlrlrrrlllrlr

theorem case09llrrlllrlrlrlrrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 20 1787) :=
  EmptyBox.join 28 50819 case09llrrlllrlrlrlrrrlllrl case09llrrlllrlrlrlrrrlllrr

theorem case09llrrlllrlrlrlrrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) :=
  EmptyBox.join 20 1787 case09llrrlllrlrlrlrrrllll case09llrrlllrlrlrlrrrlllr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) 20 3343) 2 24237) 1 23254) 4 9421) 3 15788) :=
  EmptyBox.join 5 10702 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlrll case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlrlr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) 20 3343) 2 24237) 1 23254) 4 9421) :=
  EmptyBox.join 3 15788 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlrl case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlrr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) 20 3343) 2 24237) 1 23254) :=
  EmptyBox.join 4 9421 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrll case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrlr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) 20 3343) 2 24237) :=
  EmptyBox.join 1 23254 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrl case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlrr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) 20 3343) :=
  EmptyBox.join 2 24237 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrll case09llrrlllrlrlrlrrrllrllrllrllrrlrrrlr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) 20 2624) :=
  EmptyBox.join 20 3343 case09llrrlllrlrlrlrrrllrllrllrllrrlrrrl case09llrrlllrlrlrlrrrllrllrllrllrrlrrrr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) 5 10420) :=
  EmptyBox.join 20 2624 case09llrrlllrlrlrlrrrllrllrllrllrrlrrl case09llrrlllrlrlrlrrrllrllrllrllrrlrrr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) 19 4560) :=
  EmptyBox.join 5 10420 case09llrrlllrlrlrlrrrllrllrllrllrrlrl case09llrrlllrlrlrlrrrllrllrllrllrrlrr

theorem case09llrrlllrlrlrlrrrllrllrllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) 28 33933) :=
  EmptyBox.join 19 4560 case09llrrlllrlrlrlrrrllrllrllrllrrll case09llrrlllrlrlrlrrrllrllrllrllrrlr

theorem case09llrrlllrlrlrlrrrllrllrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) 28 22877) :=
  EmptyBox.join 28 33933 case09llrrlllrlrlrlrrrllrllrllrllrrl case09llrrlllrlrlrlrrrllrllrllrllrrr

theorem case09llrrlllrlrlrlrrrllrllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 9881) :=
  EmptyBox.join 28 22877 case09llrrlllrlrlrlrrrllrllrllrllrl case09llrrlllrlrlrlrrrllrllrllrllrr

theorem case09llrrlllrlrlrlrrrllrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) :=
  EmptyBox.join 5 9881 case09llrrlllrlrlrlrrrllrllrllrlll case09llrrlllrlrlrlrrrllrllrllrllr

theorem case09llrrlllrlrlrlrrrllrllrllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 10117) 4 9421) :=
  EmptyBox.join 2 25913 case09llrrlllrlrlrlrrrllrllrllrlrrll case09llrrlllrlrlrlrrrllrllrllrlrrlr

theorem case09llrrlllrlrlrlrrrllrllrllrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 10117) 4 9421) 20 2508) :=
  EmptyBox.join 5 10546 case09llrrlllrlrlrlrrrllrllrllrlrrrrl case09llrrlllrlrlrlrrrllrllrllrlrrrrr

theorem case09llrrlllrlrlrlrrrllrllrllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 10117) 4 9421) :=
  EmptyBox.join 20 2508 case09llrrlllrlrlrlrrrllrllrllrlrrrl case09llrrlllrlrlrlrrrllrllrllrlrrrr

theorem case09llrrlllrlrlrlrrrllrllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) 5 10117) :=
  EmptyBox.join 4 9421 case09llrrlllrlrlrlrrrllrllrllrlrrl case09llrrlllrlrlrlrrrllrllrllrlrrr

theorem case09llrrlllrlrlrlrrrllrllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) 2 24941) :=
  EmptyBox.join 5 10117 case09llrrlllrlrlrlrrrllrllrllrlrl case09llrrlllrlrlrlrrrllrllrllrlrr

theorem case09llrrlllrlrlrlrrrllrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) 25 16386) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlrrrllrllrllrll case09llrrlllrlrlrlrrrllrllrllrlr

theorem case09llrrlllrlrlrlrrrllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 25 10226) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrllrllrllrl case09llrrlllrlrlrlrrrllrllrllrr

theorem case09llrrlllrlrlrlrrrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) :=
  EmptyBox.join 25 10226 case09llrrlllrlrlrlrrrllrllrlll case09llrrlllrlrlrlrrrllrllrllr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) 28 34576) 28 27291) 19 4976) 19 5942) 1 24020) :=
  EmptyBox.join 5 10543 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrlll case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrllr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) 28 34576) 28 27291) 19 4976) 19 5942) :=
  EmptyBox.join 1 24020 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrll case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrlr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) 28 34576) 28 27291) 19 4976) :=
  EmptyBox.join 19 5942 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrl case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrrr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) 28 34576) 28 27291) :=
  EmptyBox.join 19 4976 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrl case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlrr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) 28 34576) :=
  EmptyBox.join 28 27291 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrll case09llrrlllrlrlrlrrrllrllrlrlrllrllrrlr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) 28 23986) :=
  EmptyBox.join 28 34576 case09llrrlllrlrlrlrrrllrllrlrlrllrllrrl case09llrrlllrlrlrlrrrllrllrlrlrllrllrrr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) 19 3777) :=
  EmptyBox.join 28 23986 case09llrrlllrlrlrlrrrllrllrlrlrllrllrl case09llrrlllrlrlrlrrrllrllrlrlrllrllrr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) 3 15412) :=
  EmptyBox.join 19 3777 case09llrrlllrlrlrlrrrllrllrlrlrllrlll case09llrrlllrlrlrlrrrllrllrlrlrllrllr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) 20 3472) :=
  EmptyBox.join 3 15412 case09llrrlllrlrlrlrrrllrllrlrlrllrll case09llrrlllrlrlrlrrrllrllrlrlrllrlr

theorem case09llrrlllrlrlrlrrrllrllrlrlrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) 5 10117) :=
  EmptyBox.join 20 3472 case09llrrlllrlrlrlrrrllrllrlrlrllrl case09llrrlllrlrlrlrrrllrllrlrlrllrr

theorem case09llrrlllrlrlrlrrrllrllrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) 2 24941) :=
  EmptyBox.join 5 10117 case09llrrlllrlrlrlrrrllrllrlrlrlll case09llrrlllrlrlrlrrrllrllrlrlrllr

theorem case09llrrlllrlrlrlrrrllrllrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) 25 16386) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlrrrllrllrlrlrll case09llrrlllrlrlrlrrrllrllrlrlrlr

theorem case09llrrlllrlrlrlrrrllrllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 25 10635) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrllrllrlrlrl case09llrrlllrlrlrlrrrllrllrlrlrr

theorem case09llrrlllrlrlrlrrrllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) :=
  EmptyBox.join 25 10635 case09llrrlllrlrlrlrrrllrllrlrll case09llrrlllrlrlrlrrrllrllrlrlr

theorem case09llrrlllrlrlrlrrrllrllrlrrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 29 58741) 25 10859) 25 16386) 2 24941) :=
  EmptyBox.join 5 10117 case09llrrlllrlrlrlrrrllrllrlrrlrlll case09llrrlllrlrlrlrrrllrllrlrrlrllr

theorem case09llrrlllrlrlrlrrrllrllrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 29 58741) 25 10859) 25 16386) :=
  EmptyBox.join 2 24941 case09llrrlllrlrlrlrrrllrllrlrrlrll case09llrrlllrlrlrlrrrllrllrlrrlrlr

theorem case09llrrlllrlrlrlrrrllrllrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 29 58741) 25 10859) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrlrrrllrllrlrrlrl case09llrrlllrlrlrlrrrllrllrlrrlrr

theorem case09llrrlllrlrlrlrrrllrllrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) 29 58741) :=
  EmptyBox.join 25 10859 case09llrrlllrlrlrlrrrllrllrlrrll case09llrrlllrlrlrlrrrllrllrlrrlr

theorem case09llrrlllrlrlrlrrrllrllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) 4 10369) :=
  EmptyBox.join 29 58741 case09llrrlllrlrlrlrrrllrllrlrrl case09llrrlllrlrlrlrrrllrllrlrrr

theorem case09llrrlllrlrlrlrrrllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) 4 9895) :=
  EmptyBox.join 4 10369 case09llrrlllrlrlrlrrrllrllrlrl case09llrrlllrlrlrlrrrllrllrlrr

theorem case09llrrlllrlrlrlrrrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) 29 61589) :=
  EmptyBox.join 4 9895 case09llrrlllrlrlrlrrrllrllrll case09llrrlllrlrlrlrrrllrllrlr

theorem case09llrrlllrlrlrlrrrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) 20 1730) :=
  EmptyBox.join 29 61589 case09llrrlllrlrlrlrrrllrllrl case09llrrlllrlrlrlrrrllrllrr

theorem case09llrrlllrlrlrlrrrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) 28 49201) :=
  EmptyBox.join 20 1730 case09llrrlllrlrlrlrrrllrlll case09llrrlllrlrlrlrrrllrllr

theorem case09llrrlllrlrlrlrrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) 19 7202) :=
  EmptyBox.join 28 49201 case09llrrlllrlrlrlrrrllrll case09llrrlllrlrlrlrrrllrlr

theorem case09llrrlllrlrlrlrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) 3 14708) :=
  EmptyBox.join 19 7202 case09llrrlllrlrlrlrrrllrl case09llrrlllrlrlrlrrrllrr

theorem case09llrrlllrlrlrlrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) 20 4284) :=
  EmptyBox.join 3 14708 case09llrrlllrlrlrlrrrlll case09llrrlllrlrlrlrrrllr

theorem case09llrrlllrlrlrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) 29 66496) :=
  EmptyBox.join 20 4284 case09llrrlllrlrlrlrrrll case09llrrlllrlrlrlrrrlr

theorem case09llrrlllrlrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) 3 13494) :=
  EmptyBox.join 29 66496 case09llrrlllrlrlrlrrrl case09llrrlllrlrlrlrrrr

theorem case09llrrlllrlrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) 4 9078) :=
  EmptyBox.join 3 13494 case09llrrlllrlrlrlrrl case09llrrlllrlrlrlrrr

theorem case09llrrlllrlrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 5 8867) :=
  EmptyBox.join 4 9078 case09llrrlllrlrlrlrl case09llrrlllrlrlrlrr

theorem case09llrrlllrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) :=
  EmptyBox.join 5 8867 case09llrrlllrlrlrll case09llrrlllrlrlrlr

theorem case09llrrlllrlrlrrlllllrllrllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) 28 44099) 3 12071) 2 28298) 29 64936) 20 3187) :=
  EmptyBox.join 4 7065 case09llrrlllrlrlrrlllllrllrllrllll case09llrrlllrlrlrrlllllrllrllrlllr

theorem case09llrrlllrlrlrrlllllrllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) 28 44099) 3 12071) 2 28298) 29 64936) :=
  EmptyBox.join 20 3187 case09llrrlllrlrlrrlllllrllrllrlll case09llrrlllrlrlrrlllllrllrllrllr

theorem case09llrrlllrlrlrrlllllrllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) 28 44099) 3 12071) 2 28298) :=
  EmptyBox.join 29 64936 case09llrrlllrlrlrrlllllrllrllrll case09llrrlllrlrlrrlllllrllrllrlr

theorem case09llrrlllrlrlrrlllllrllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) 28 44099) 3 12071) :=
  EmptyBox.join 2 28298 case09llrrlllrlrlrrlllllrllrllrl case09llrrlllrlrlrrlllllrllrllrr

theorem case09llrrlllrlrlrrlllllrllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) 28 44099) :=
  EmptyBox.join 3 12071 case09llrrlllrlrlrrlllllrllrlll case09llrrlllrlrlrrlllllrllrllr

theorem case09llrrlllrlrlrrlllllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) 19 6600) :=
  EmptyBox.join 28 44099 case09llrrlllrlrlrrlllllrllrll case09llrrlllrlrlrrlllllrllrlr

theorem case09llrrlllrlrlrrlllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) 5 7892) :=
  EmptyBox.join 19 6600 case09llrrlllrlrlrrlllllrllrl case09llrrlllrlrlrrlllllrllrr

theorem case09llrrlllrlrlrrlllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) 25 16386) :=
  EmptyBox.join 5 7892 case09llrrlllrlrlrrlllllrlll case09llrrlllrlrlrrlllllrllr

theorem case09llrrlllrlrlrrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) 4 7871) :=
  EmptyBox.join 25 16386 case09llrrlllrlrlrrlllllrll case09llrrlllrlrlrrlllllrlr

theorem case09llrrlllrlrlrrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) 20 1855) :=
  EmptyBox.join 4 7871 case09llrrlllrlrlrrlllllrl case09llrrlllrlrlrrlllllrr

theorem case09llrrlllrlrlrrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) 2 29571) :=
  EmptyBox.join 20 1855 case09llrrlllrlrlrrllllll case09llrrlllrlrlrrlllllr

theorem case09llrrlllrlrlrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) 20 4261) :=
  EmptyBox.join 2 29571 case09llrrlllrlrlrrlllll case09llrrlllrlrlrrllllr

theorem case09llrrlllrlrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70321) :=
  EmptyBox.join 20 4261 case09llrrlllrlrlrrllll case09llrrlllrlrlrrlllr

theorem case09llrrlllrlrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) :=
  EmptyBox.join 29 70321 case09llrrlllrlrlrrlll case09llrrlllrlrlrrllr

theorem case09llrrlllrlrlrrlrlrllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) 2 29571) 19 7668) 28 42878) 4 7827) 20 2327) :=
  EmptyBox.join 5 10155 case09llrrlllrlrlrrlrlrllllrrl case09llrrlllrlrlrrlrlrllllrrr

theorem case09llrrlllrlrlrrlrlrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) 2 29571) 19 7668) 28 42878) 4 7827) :=
  EmptyBox.join 20 2327 case09llrrlllrlrlrrlrlrllllrl case09llrrlllrlrlrrlrlrllllrr

theorem case09llrrlllrlrlrrlrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) 2 29571) 19 7668) 28 42878) :=
  EmptyBox.join 4 7827 case09llrrlllrlrlrrlrlrlllll case09llrrlllrlrlrrlrlrllllr

theorem case09llrrlllrlrlrrlrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) 2 29571) 19 7668) :=
  EmptyBox.join 28 42878 case09llrrlllrlrlrrlrlrllll case09llrrlllrlrlrrlrlrlllr

theorem case09llrrlllrlrlrrlrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) 2 29571) :=
  EmptyBox.join 19 7668 case09llrrlllrlrlrrlrlrlll case09llrrlllrlrlrrlrlrllr

theorem case09llrrlllrlrlrrlrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) 20 4385) :=
  EmptyBox.join 2 29571 case09llrrlllrlrlrrlrlrll case09llrrlllrlrlrrlrlrlr

theorem case09llrrlllrlrlrrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) 3 11572) :=
  EmptyBox.join 20 4385 case09llrrlllrlrlrrlrlrl case09llrrlllrlrlrrlrlrr

theorem case09llrrlllrlrlrrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) 29 70438) :=
  EmptyBox.join 3 11572 case09llrrlllrlrlrrlrll case09llrrlllrlrlrrlrlr

theorem case09llrrlllrlrlrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 5 9078) :=
  EmptyBox.join 29 70438 case09llrrlllrlrlrrlrl case09llrrlllrlrlrrlrr

theorem case09llrrlllrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) :=
  EmptyBox.join 5 9078 case09llrrlllrlrlrrll case09llrrlllrlrlrrlr

theorem case09llrrlllrlrlrrrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 20 2505) 5 9078) 29 69498) 2 29571) :=
  EmptyBox.join 3 13071 case09llrrlllrlrlrrrrrlll case09llrrlllrlrlrrrrrllr

theorem case09llrrlllrlrlrrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 20 2505) 5 9078) 29 69498) :=
  EmptyBox.join 2 29571 case09llrrlllrlrlrrrrrll case09llrrlllrlrlrrrrrlr

theorem case09llrrlllrlrlrrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 20 2505) 5 9078) :=
  EmptyBox.join 29 69498 case09llrrlllrlrlrrrrrl case09llrrlllrlrlrrrrrr

theorem case09llrrlllrlrlrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) 20 2505) :=
  EmptyBox.join 5 9078 case09llrrlllrlrlrrrrl case09llrrlllrlrlrrrrr

theorem case09llrrlllrlrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) 4 9032) :=
  EmptyBox.join 20 2505 case09llrrlllrlrlrrrl case09llrrlllrlrlrrrr

theorem case09llrrlllrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) 2 27256) :=
  EmptyBox.join 4 9032 case09llrrlllrlrlrrl case09llrrlllrlrlrrr

theorem case09llrrlllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) 5 6393) :=
  EmptyBox.join 2 27256 case09llrrlllrlrlrl case09llrrlllrlrlrr

theorem case09llrrlllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) 29 77863) :=
  EmptyBox.join 5 6393 case09llrrlllrlrll case09llrrlllrlrlr

theorem case09llrrlllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) 29 52456) :=
  EmptyBox.join 29 77863 case09llrrlllrlrl case09llrrlllrlrr

theorem case09llrrlllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) 20 6168) :=
  EmptyBox.join 29 52456 case09llrrlllrll case09llrrlllrlr

theorem case09llrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 4 6393) :=
  EmptyBox.join 20 6168 case09llrrlllrl case09llrrlllrr

theorem case09llrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) :=
  EmptyBox.join 4 6393 case09llrrllll case09llrrlllr

theorem case09llrrllrlrlrrlllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) 2 25949) 20 6532) 5 8337) 20 3064) 4 13495) :=
  EmptyBox.join 3 12393 case09llrrllrlrlrrlllrrll case09llrrllrlrlrrlllrrlr

theorem case09llrrllrlrlrrlllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) 2 25949) 20 6532) 5 8337) 20 3064) :=
  EmptyBox.join 4 13495 case09llrrllrlrlrrlllrrl case09llrrllrlrlrrlllrrr

theorem case09llrrllrlrlrrlllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) 2 25949) 20 6532) 5 8337) :=
  EmptyBox.join 20 3064 case09llrrllrlrlrrlllrl case09llrrllrlrlrrlllrr

theorem case09llrrllrlrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) 2 25949) 20 6532) :=
  EmptyBox.join 5 8337 case09llrrllrlrlrrllll case09llrrllrlrlrrlllr

theorem case09llrrllrlrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) 2 25949) :=
  EmptyBox.join 20 6532 case09llrrllrlrlrrlll case09llrrllrlrlrrllr

theorem case09llrrllrlrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) 4 15653) :=
  EmptyBox.join 2 25949 case09llrrllrlrlrrll case09llrrllrlrlrrlr

theorem case09llrrllrlrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) 29 35250) :=
  EmptyBox.join 4 15653 case09llrrllrlrlrrl case09llrrllrlrlrrr

theorem case09llrrllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) 29 16551) :=
  EmptyBox.join 29 35250 case09llrrllrlrlrl case09llrrllrlrlrr

theorem case09llrrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) 2 29655) :=
  EmptyBox.join 29 16551 case09llrrllrlrll case09llrrllrlrlr

theorem case09llrrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 5 4628) :=
  EmptyBox.join 2 29655 case09llrrllrlrl case09llrrllrlrr

theorem case09llrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) :=
  EmptyBox.join 5 4628 case09llrrllrll case09llrrllrlr

theorem case09llrrllrrllllrllrlrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) 20 4963) 2 25142) 25 16386) 11 10782) 11 20524) :=
  EmptyBox.join 4 11757 case09llrrllrrllllrllrlrlllllrll case09llrrllrrllllrllrlrlllllrlr

theorem case09llrrllrrllllrllrlrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) 20 4963) 2 25142) 25 16386) 11 10782) :=
  EmptyBox.join 11 20524 case09llrrllrrllllrllrlrlllllrl case09llrrllrrllllrllrlrlllllrr

theorem case09llrrllrrllllrllrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) 20 4963) 2 25142) 25 16386) :=
  EmptyBox.join 11 10782 case09llrrllrrllllrllrlrllllll case09llrrllrrllllrllrlrlllllr

theorem case09llrrllrrllllrllrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) 20 4963) 2 25142) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrllrlrlllll case09llrrllrrllllrllrlrllllr

theorem case09llrrllrrllllrllrlrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) 20 4963) :=
  EmptyBox.join 2 25142 case09llrrllrrllllrllrlrllll case09llrrllrrllllrllrlrlllr

theorem case09llrrllrrllllrllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) 4 12508) :=
  EmptyBox.join 20 4963 case09llrrllrrllllrllrlrlll case09llrrllrrllllrllrlrllr

theorem case09llrrllrrllllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) 19 9852) :=
  EmptyBox.join 4 12508 case09llrrllrrllllrllrlrll case09llrrllrrllllrllrlrlr

theorem case09llrrllrrllllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) 5 9078) :=
  EmptyBox.join 19 9852 case09llrrllrrllllrllrlrl case09llrrllrrllllrllrlrr

theorem case09llrrllrrllllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) 4 13708) :=
  EmptyBox.join 5 9078 case09llrrllrrllllrllrll case09llrrllrrllllrllrlr

theorem case09llrrllrrllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2678) :=
  EmptyBox.join 4 13708 case09llrrllrrllllrllrl case09llrrllrrllllrllrr

theorem case09llrrllrrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) :=
  EmptyBox.join 20 2678 case09llrrllrrllllrlll case09llrrllrrllllrllr

theorem case09llrrllrrllllrlrrlrlllllllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 9958) 25 16386) :=
  EmptyBox.join 5 9594 case09llrrllrrllllrlrrlrlllllllllrll case09llrrllrrllllrlrrlrlllllllllrlr

theorem case09llrrllrrllllrlrrlrlllllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 9958) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrlrrlrlllllllllrl case09llrrllrrllllrlrrlrlllllllllrr

theorem case09llrrllrrllllrlrrlrlllllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) :=
  EmptyBox.join 25 9958 case09llrrllrrllllrlrrlrllllllllll case09llrrllrrllllrlrrlrlllllllllr

theorem case09llrrllrrllllrlrrlrllllllllrrlrrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) 20 3141) 3 12917) 1 27854) 2 23978) 29 53070) :=
  EmptyBox.join 4 11808 case09llrrllrrllllrlrrlrllllllllrrlrrlllll case09llrrllrrllllrlrrlrllllllllrrlrrllllr

theorem case09llrrllrrllllrlrrlrllllllllrrlrrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) 20 3141) 3 12917) 1 27854) 2 23978) :=
  EmptyBox.join 29 53070 case09llrrllrrllllrlrrlrllllllllrrlrrllll case09llrrllrrllllrlrrlrllllllllrrlrrlllr

theorem case09llrrllrrllllrlrrlrllllllllrrlrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) 20 3141) 3 12917) 1 27854) :=
  EmptyBox.join 2 23978 case09llrrllrrllllrlrrlrllllllllrrlrrlll case09llrrllrrllllrlrrlrllllllllrrlrrllr

theorem case09llrrllrrllllrlrrlrllllllllrrlrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) 20 3141) 3 12917) :=
  EmptyBox.join 1 27854 case09llrrllrrllllrlrrlrllllllllrrlrrll case09llrrllrrllllrlrrlrllllllllrrlrrlr

theorem case09llrrllrrllllrlrrlrllllllllrrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) 20 3141) :=
  EmptyBox.join 3 12917 case09llrrllrrllllrlrrlrllllllllrrlrrl case09llrrllrrllllrlrrlrllllllllrrlrrr

theorem case09llrrllrrllllrlrrlrllllllllrrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) 5 9533) :=
  EmptyBox.join 20 3141 case09llrrllrrllllrlrrlrllllllllrrlrl case09llrrllrrllllrlrrlrllllllllrrlrr

theorem case09llrrllrrllllrlrrlrllllllllrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) 25 16387) :=
  EmptyBox.join 5 9533 case09llrrllrrllllrlrrlrllllllllrrll case09llrrllrrllllrlrrlrllllllllrrlr

theorem case09llrrllrrllllrlrrlrllllllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) 25 10173) :=
  EmptyBox.join 25 16387 case09llrrllrrllllrlrrlrllllllllrrl case09llrrllrrllllrlrrlrllllllllrrr

theorem case09llrrllrrllllrlrrlrllllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) 4 11537) :=
  EmptyBox.join 25 10173 case09llrrllrrllllrlrrlrllllllllrl case09llrrllrrllllrlrrlrllllllllrr

theorem case09llrrllrrllllrlrrlrllllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 58063) :=
  EmptyBox.join 4 11537 case09llrrllrrllllrlrrlrlllllllll case09llrrllrrllllrlrrlrllllllllr

theorem case09llrrllrrllllrlrrlrlllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) :=
  EmptyBox.join 29 58063 case09llrrllrrllllrlrrlrllllllll case09llrrllrrllllrlrrlrlllllllr

theorem case09llrrllrrllllrlrrlrllllllrllrlrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 25 10101) 25 16386) 5 9523) 20 3761) 19 4852) :=
  EmptyBox.join 3 13748 case09llrrllrrllllrlrrlrllllllrllrlrlrl case09llrrllrrllllrlrrlrllllllrllrlrlrr

theorem case09llrrllrrllllrlrrlrllllllrllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 25 10101) 25 16386) 5 9523) 20 3761) :=
  EmptyBox.join 19 4852 case09llrrllrrllllrlrrlrllllllrllrlrll case09llrrllrrllllrlrrlrllllllrllrlrlr

theorem case09llrrllrrllllrlrrlrllllllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 25 10101) 25 16386) 5 9523) :=
  EmptyBox.join 20 3761 case09llrrllrrllllrlrrlrllllllrllrlrl case09llrrllrrllllrlrrlrllllllrllrlrr

theorem case09llrrllrrllllrlrrlrllllllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 25 10101) 25 16386) :=
  EmptyBox.join 5 9523 case09llrrllrrllllrlrrlrllllllrllrll case09llrrllrrllllrlrrlrllllllrllrlr

theorem case09llrrllrrllllrlrrlrllllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 25 10101) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrlrrlrllllllrllrl case09llrrllrrllllrlrrlrllllllrllrr

theorem case09llrrllrrllllrlrrlrllllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) :=
  EmptyBox.join 25 10101 case09llrrllrrllllrlrrlrllllllrlll case09llrrllrrllllrlrrlrllllllrllr

theorem case09llrrllrrllllrlrrlrllllllrlrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 20 3024) 25 10301) 25 16386) 2 24087) :=
  EmptyBox.join 5 9533 case09llrrllrrllllrlrrlrllllllrlrrrlll case09llrrllrrllllrlrrlrllllllrlrrrllr

theorem case09llrrllrrllllrlrrlrllllllrlrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 20 3024) 25 10301) 25 16386) :=
  EmptyBox.join 2 24087 case09llrrllrrllllrlrrlrllllllrlrrrll case09llrrllrrllllrlrrlrllllllrlrrrlr

theorem case09llrrllrrllllrlrrlrllllllrlrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 20 3024) 25 10301) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrlrrlrllllllrlrrrl case09llrrllrrllllrlrrlrllllllrlrrrr

theorem case09llrrllrrllllrlrrlrllllllrlrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) 20 3024) :=
  EmptyBox.join 25 10301 case09llrrllrrllllrlrrlrllllllrlrrl case09llrrllrrllllrlrrlrllllllrlrrr

theorem case09llrrllrrllllrlrrlrllllllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) 4 11498) :=
  EmptyBox.join 20 3024 case09llrrllrrllllrlrrlrllllllrlrl case09llrrllrrllllrlrrlrllllllrlrr

theorem case09llrrllrrllllrlrrlrllllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) 29 59275) :=
  EmptyBox.join 4 11498 case09llrrllrrllllrlrrlrllllllrll case09llrrllrrllllrlrrlrllllllrlr

theorem case09llrrllrrllllrlrrlrllllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13358) :=
  EmptyBox.join 29 59275 case09llrrllrrllllrlrrlrllllllrl case09llrrllrrllllrlrrlrllllllrr

theorem case09llrrllrrllllrlrrlrllllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) :=
  EmptyBox.join 3 13358 case09llrrllrrllllrlrrlrlllllll case09llrrllrrllllrlrrlrllllllr

theorem case09llrrllrrllllrlrrlrlllllrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 29 58223) 4 11539) 1 23265) 20 3023) :=
  EmptyBox.join 5 10535 case09llrrllrrllllrlrrlrlllllrllrlrl case09llrrllrrllllrlrrlrlllllrllrlrr

theorem case09llrrllrrllllrlrrlrlllllrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 29 58223) 4 11539) 1 23265) :=
  EmptyBox.join 20 3023 case09llrrllrrllllrlrrlrlllllrllrll case09llrrllrrllllrlrrlrlllllrllrlr

theorem case09llrrllrrllllrlrrlrlllllrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 29 58223) 4 11539) :=
  EmptyBox.join 1 23265 case09llrrllrrllllrlrrlrlllllrllrl case09llrrllrrllllrlrrlrlllllrllrr

theorem case09llrrllrrllllrlrrlrlllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 29 58223) :=
  EmptyBox.join 4 11539 case09llrrllrrllllrlrrlrlllllrlll case09llrrllrrllllrlrrlrlllllrllr

theorem case09llrrllrrllllrlrrlrlllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) :=
  EmptyBox.join 29 58223 case09llrrllrrllllrlrrlrlllllrll case09llrrllrrllllrlrrlrlllllrlr

theorem case09llrrllrrllllrlrrlrlllllrrrrllrlr : EmptyBox (config 20 9) (setLo (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) 2 24048) 1 27032) 25 11557) 25 16386) 3 13738) :=
  EmptyBox.join 2 23624 case09llrrllrrllllrlrrlrlllllrrrrllrlrl case09llrrllrrllllrlrrlrlllllrrrrllrlrr

theorem case09llrrllrrllllrlrrlrlllllrrrrllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) 2 24048) 1 27032) 25 11557) 25 16386) :=
  EmptyBox.join 3 13738 case09llrrllrrllllrlrrlrlllllrrrrllrll case09llrrllrrllllrlrrlrlllllrrrrllrlr

theorem case09llrrllrrllllrlrrlrlllllrrrrllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) 2 24048) 1 27032) 25 11557) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrlrrlrlllllrrrrllrl case09llrrllrrllllrlrrlrlllllrrrrllrr

theorem case09llrrllrrllllrlrrlrlllllrrrrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) 2 24048) 1 27032) :=
  EmptyBox.join 25 11557 case09llrrllrrllllrlrrlrlllllrrrrlll case09llrrllrrllllrlrrlrlllllrrrrllr

theorem case09llrrllrrllllrlrrlrlllllrrrrl : EmptyBox (config 20 9) (setHi (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) 2 24048) :=
  EmptyBox.join 1 27032 case09llrrllrrllllrlrrlrlllllrrrrll case09llrrllrrllllrlrrlrlllllrrrrlr

theorem case09llrrllrrllllrlrrlrlllllrrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) 29 55098) :=
  EmptyBox.join 2 24048 case09llrrllrrllllrlrrlrlllllrrrrl case09llrrllrrllllrlrrlrlllllrrrrr

theorem case09llrrllrrllllrlrrlrlllllrrr : EmptyBox (config 20 9) (setLo (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) 4 11511) :=
  EmptyBox.join 29 55098 case09llrrllrrllllrlrrlrlllllrrrl case09llrrllrrllllrlrrlrlllllrrrr

theorem case09llrrllrrllllrlrrlrlllllrr : EmptyBox (config 20 9) (setLo (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) 3 13320) :=
  EmptyBox.join 4 11511 case09llrrllrrllllrlrrlrlllllrrl case09llrrllrrllllrlrrlrlllllrrr

theorem case09llrrllrrllllrlrrlrlllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) 5 10027) :=
  EmptyBox.join 3 13320 case09llrrllrrllllrlrrlrlllllrl case09llrrllrrllllrlrrlrlllllrr

theorem case09llrrllrrllllrlrrlrlllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4328) :=
  EmptyBox.join 5 10027 case09llrrllrrllllrlrrlrllllll case09llrrllrrllllrlrrlrlllllr

theorem case09llrrllrrllllrlrrlrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) :=
  EmptyBox.join 20 4328 case09llrrllrrllllrlrrlrlllll case09llrrllrrllllrlrrlrllllr

theorem case09llrrllrrllllrlrrlrlllrllllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 29 58758) 2 24112) 25 10398) 25 16386) 4 11498) :=
  EmptyBox.join 5 9589 case09llrrllrrllllrlrrlrlllrllllrlll case09llrrllrrllllrlrrlrlllrllllrllr

theorem case09llrrllrrllllrlrrlrlllrllllrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 29 58758) 2 24112) 25 10398) 25 16386) :=
  EmptyBox.join 4 11498 case09llrrllrrllllrlrrlrlllrllllrll case09llrrllrrllllrlrrlrlllrllllrlr

theorem case09llrrllrrllllrlrrlrlllrllllr : EmptyBox (config 20 9) (setLo (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 29 58758) 2 24112) 25 10398) :=
  EmptyBox.join 25 16386 case09llrrllrrllllrlrrlrlllrllllrl case09llrrllrrllllrlrrlrlllrllllrr

theorem case09llrrllrrllllrlrrlrlllrllll : EmptyBox (config 20 9) (setHi (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 29 58758) 2 24112) :=
  EmptyBox.join 25 10398 case09llrrllrrllllrlrrlrlllrlllll case09llrrllrrllllrlrrlrlllrllllr

theorem case09llrrllrrllllrlrrlrlllrlll : EmptyBox (config 20 9) (setHi (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 29 58758) :=
  EmptyBox.join 2 24112 case09llrrllrrllllrlrrlrlllrllll case09llrrllrrllllrlrrlrlllrlllr

theorem case09llrrllrrllllrlrrlrlllrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) :=
  EmptyBox.join 29 58758 case09llrrllrrllllrlrrlrlllrlll case09llrrllrrllllrlrrlrlllrllr

theorem case09llrrllrrllllrlrrlrlllrlrll : EmptyBox (config 20 9) (setHi (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 2 23980) 29 59264) :=
  EmptyBox.join 4 11498 case09llrrllrrllllrlrrlrlllrlrlll case09llrrllrrllllrlrrlrlllrlrllr

theorem case09llrrllrrllllrlrrlrlllrlrl : EmptyBox (config 20 9) (setHi (setLo (setHi (setLo (setHi (setHi (setHi (setLo (setHi (setLo (setLo (setHi (setLo (setHi (setHi (setHi (setHi (setLo (setLo (setHi (setHi (setLo (setLo (setHi (setHi (seed (config 20 9)) 5 19005) 4 19005) 3 9503) 2 23265) 5 11023) 20 9407) 4 11023) 29 48790) 29 84551) 2 27256) 29 63810) 4 15653) 5 6393) 20 6577) 3 12393) 20 2377) 4 13432) 5 9044) 2 24963) 4 12153) 19 8082) 3 14069) 20 4190) 5 10192) 2 23980) :=
  EmptyBox.join 29 59264 case09llrrllrrllllrlrrlrlllrlrll case09llrrllrrllllrlrrlrlllrlrlr
