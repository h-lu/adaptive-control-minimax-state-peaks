module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S003.Data

/-! Terminal root 16. The kernel checks every transition on 162,099 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_0 2917 481)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 2917 481 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_0 2264 653)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 2264 653 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1138 1126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1138 1126 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 555 583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 555 583 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 555)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 555 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_4 2067 1359)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 2067 1359 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_4 534 1533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 534 1533 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_3 2548 878) (Block.part data4_4 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2548 878 (by decide +kernel)) (Block.ok.part holds4_4 0 534 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 1096 1452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1096 1452 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 2929 497) (Block.part data4_3 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2929 497 (by decide +kernel)) (Block.ok.part holds4_3 0 1096 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1338 1591)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1338 1591 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3179 247) (Block.part data4_2 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3179 247 (by decide +kernel)) (Block.ok.part holds4_2 0 1338 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1555 1624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1555 1624 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3310 115) (Block.part data4_1 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3310 115 (by decide +kernel)) (Block.ok.part holds4_1 0 1555 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1567 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1567 1743 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1567 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_10 950 2805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 950 2805 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 1567 2187) (Block.part data3_10 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1567 2187 (by decide +kernel)) (Block.ok.part holds3_10 0 950 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 2129 1626) (Block.part data3_9 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2129 1626 (by decide +kernel)) (Block.ok.part holds3_9 0 1567 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 2527 1227) (Block.part data3_8 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2527 1227 (by decide +kernel)) (Block.ok.part holds3_8 0 2129 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 3003 752) (Block.part data3_7 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3003 752 (by decide +kernel)) (Block.ok.part holds3_7 0 2527 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 3467 287) (Block.part data3_6 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3467 287 (by decide +kernel)) (Block.ok.part holds3_6 0 3003 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_5 280 3187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 280 3187 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1064 2691) (Block.part data3_5 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1064 2691 (by decide +kernel)) (Block.ok.part holds3_5 0 280 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 1764 1990) (Block.part data3_4 0 1064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1764 1990 (by decide +kernel)) (Block.ok.part holds3_4 0 1064 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2338 1417) (Block.part data3_3 0 1764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2338 1417 (by decide +kernel)) (Block.ok.part holds3_3 0 1764 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2751 1003) (Block.part data3_2 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2751 1003 (by decide +kernel)) (Block.ok.part holds3_2 0 2338 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3282 472) (Block.part data3_1 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3282 472 (by decide +kernel)) (Block.ok.part holds3_1 0 2751 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3282 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_12 477 3494)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 477 3494 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 647 3323) (Block.part data2_12 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 647 3323 (by decide +kernel)) (Block.ok.part holds2_12 0 477 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 792 3178) (Block.part data2_11 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 792 3178 (by decide +kernel)) (Block.ok.part holds2_11 0 647 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 848 3122) (Block.part data2_10 0 792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 848 3122 (by decide +kernel)) (Block.ok.part holds2_10 0 792 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 855 3115) (Block.part data2_9 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 855 3115 (by decide +kernel)) (Block.ok.part holds2_9 0 848 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 774 3196) (Block.part data2_8 0 855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 774 3196 (by decide +kernel)) (Block.ok.part holds2_8 0 855 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 546 3425) (Block.part data2_7 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 546 3425 (by decide +kernel)) (Block.ok.part holds2_7 0 774 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 491 3479) (Block.part data2_6 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 491 3479 (by decide +kernel)) (Block.ok.part holds2_6 0 546 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 436 3534) (Block.part data2_5 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 436 3534 (by decide +kernel)) (Block.ok.part holds2_5 0 491 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 500 3470) (Block.part data2_4 0 436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 500 3470 (by decide +kernel)) (Block.ok.part holds2_4 0 436 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 502 3468) (Block.part data2_3 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 502 3468 (by decide +kernel)) (Block.ok.part holds2_3 0 500 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 274 3696) (Block.part data2_2 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 274 3696 (by decide +kernel)) (Block.ok.part holds2_2 0 502 (by decide +kernel)))
