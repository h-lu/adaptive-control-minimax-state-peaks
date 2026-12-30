module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S029S004.Data

/-! Terminal root 16. The kernel checks every transition on 162,314 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 282 424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 282 424 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 282 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_1 1753 1298)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1753 1298 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 311 1442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 311 1442 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_0 2677 373) (Block.part data5_1 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2677 373 (by decide +kernel)) (Block.ok.part holds5_1 0 311 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 2071 606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 2071 606 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1084 987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1084 987 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1084)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1084 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_5 2416 1518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 2416 1518 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_5 763 1653)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 763 1653 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_4 2947 987) (Block.part data4_5 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2947 987 (by decide +kernel)) (Block.ok.part holds4_5 0 763 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_4 1219 1728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 1219 1728 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_3 3546 388) (Block.part data4_4 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3546 388 (by decide +kernel)) (Block.ok.part holds4_4 0 1219 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 1923 1623)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1923 1623 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 3898 36) (Block.part data4_3 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3898 36 (by decide +kernel)) (Block.ok.part holds4_3 0 1923 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1811 2087)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1811 2087 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3761 173) (Block.part data4_2 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3761 173 (by decide +kernel)) (Block.ok.part holds4_2 0 1811 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1888 1873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1888 1873 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3909 25) (Block.part data4_1 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3909 25 (by decide +kernel)) (Block.ok.part holds4_1 0 1888 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1957 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1957 1952 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1957 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.part data3_12 544 3320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_12 544 3320 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_11 1379 2485) (Block.part data3_12 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1379 2485 (by decide +kernel)) (Block.ok.part holds3_12 0 544 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_10 2049 1815) (Block.part data3_11 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2049 1815 (by decide +kernel)) (Block.ok.part holds3_11 0 1379 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_9 2726 1138) (Block.part data3_10 0 2049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2726 1138 (by decide +kernel)) (Block.ok.part holds3_10 0 2049 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_8 3542 322) (Block.part data3_9 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3542 322 (by decide +kernel)) (Block.ok.part holds3_9 0 2726 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 616 2926)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 616 2926 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 1690 2174) (Block.part data3_8 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1690 2174 (by decide +kernel)) (Block.ok.part holds3_8 0 616 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 2947 917) (Block.part data3_7 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2947 917 (by decide +kernel)) (Block.ok.part holds3_7 0 1690 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_6 272 2675)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 272 2675 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 1318 2546) (Block.part data3_6 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1318 2546 (by decide +kernel)) (Block.ok.part holds3_6 0 272 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 2334 1530) (Block.part data3_5 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2334 1530 (by decide +kernel)) (Block.ok.part holds3_5 0 1318 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3231 633) (Block.part data3_4 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3231 633 (by decide +kernel)) (Block.ok.part holds3_4 0 2334 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 173 3058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 173 3058 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1178 2686) (Block.part data3_3 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1178 2686 (by decide +kernel)) (Block.ok.part holds3_3 0 173 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2169 1695) (Block.part data3_2 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2169 1695 (by decide +kernel)) (Block.ok.part holds3_2 0 1178 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3053 810) (Block.part data3_1 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3053 810 (by decide +kernel)) (Block.ok.part holds3_1 0 2169 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3053 (by decide +kernel))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_15 3411 459) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3411 459 (by decide +kernel)) holds2_16)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_14 3381 489) (Block.part data2_15 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3381 489 (by decide +kernel)) (Block.ok.part holds2_15 0 3411 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_13 3526 344) (Block.part data2_14 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3526 344 (by decide +kernel)) (Block.ok.part holds2_14 0 3381 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 3400 470) (Block.part data2_13 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3400 470 (by decide +kernel)) (Block.ok.part holds2_13 0 3526 (by decide +kernel)))
