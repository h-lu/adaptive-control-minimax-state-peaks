module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081S005.Data

/-! Terminal root 16. The kernel checks every transition on 160,042 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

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

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1864 1140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1864 1140 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 903 961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 903 961 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 903 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_2 2490 1003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 2490 1003 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_2 1567 923)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1567 923 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_2 544 1023)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 544 1023 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_1 3026 467) (Block.part data4_2 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3026 467 (by decide +kernel)) (Block.ok.part holds4_2 0 544 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_1 2027 999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 2027 999 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_1 1012 1015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1012 1015 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_0 3382 111) (Block.part data4_1 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3382 111 (by decide +kernel)) (Block.ok.part holds4_1 0 1012 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 2274 1108)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 2274 1108 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1107 1167)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1107 1167 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1107 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.part data3_9 1220 2442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 1220 2442 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_8 2503 1159) (Block.part data3_9 0 1220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2503 1159 (by decide +kernel)) (Block.ok.part holds3_9 0 1220 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 86 2417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 86 2417 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 1105 2557) (Block.part data3_8 0 86))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1105 2557 (by decide +kernel)) (Block.ok.part holds3_8 0 86 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 2096 1566) (Block.part data3_7 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2096 1566 (by decide +kernel)) (Block.ok.part holds3_7 0 1105 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 3239 423) (Block.part data3_6 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3239 423 (by decide +kernel)) (Block.ok.part holds3_6 0 2096 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_5 351 2888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 351 2888 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 1118 2544) (Block.part data3_5 0 351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1118 2544 (by decide +kernel)) (Block.ok.part holds3_5 0 351 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 2102 1560) (Block.part data3_4 0 1118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2102 1560 (by decide +kernel)) (Block.ok.part holds3_4 0 1118 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 3055 607) (Block.part data3_3 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3055 607 (by decide +kernel)) (Block.ok.part holds3_3 0 2102 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 374 2681)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 374 2681 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1441 2221) (Block.part data3_2 0 374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1441 2221 (by decide +kernel)) (Block.ok.part holds3_2 0 374 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2520 1142) (Block.part data3_1 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2520 1142 (by decide +kernel)) (Block.ok.part holds3_1 0 1441 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2520 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_12 3779 74) data2_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3779 74 (by decide +kernel)) holds2_13)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 3819 34) (Block.part data2_12 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3819 34 (by decide +kernel)) (Block.ok.part holds2_12 0 3779 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 3784 69) (Block.part data2_11 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3784 69 (by decide +kernel)) (Block.ok.part holds2_11 0 3819 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3562 291) (Block.part data2_10 0 3784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3562 291 (by decide +kernel)) (Block.ok.part holds2_10 0 3784 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3447 406) (Block.part data2_9 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3447 406 (by decide +kernel)) (Block.ok.part holds2_9 0 3562 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3553 299) (Block.part data2_8 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3553 299 (by decide +kernel)) (Block.ok.part holds2_8 0 3447 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3505 348) (Block.part data2_7 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3505 348 (by decide +kernel)) (Block.ok.part holds2_7 0 3553 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 3409 444) (Block.part data2_6 0 3505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3409 444 (by decide +kernel)) (Block.ok.part holds2_6 0 3505 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3454 399) (Block.part data2_5 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3454 399 (by decide +kernel)) (Block.ok.part holds2_5 0 3409 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3507 346) (Block.part data2_4 0 3454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3507 346 (by decide +kernel)) (Block.ok.part holds2_4 0 3454 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3485 368) (Block.part data2_3 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3485 368 (by decide +kernel)) (Block.ok.part holds2_3 0 3507 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3446 407) (Block.part data2_2 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3446 407 (by decide +kernel)) (Block.ok.part holds2_2 0 3485 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3606 246) (Block.part data2_1 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3606 246 (by decide +kernel)) (Block.ok.part holds2_1 0 3446 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3606 (by decide +kernel))
