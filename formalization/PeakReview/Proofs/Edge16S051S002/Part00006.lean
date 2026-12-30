module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S002.Data

/-! Terminal root 16. The kernel checks every transition on 163,128 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S002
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
  Block.pass (b := (Block.part data6_0 247 395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 247 395 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 247 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_1 1902 760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1902 760 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_1 1137 765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1137 765 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 358 779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 358 779 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_0 2303 359) (Block.part data5_1 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2303 359 (by decide +kernel)) (Block.ok.part holds5_1 0 358 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1678 625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1678 625 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 979 699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 979 699 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 979)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 979 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_6 2025 1702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 2025 1702 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_6 433 1592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 433 1592 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_5 2303 1423) (Block.part data4_6 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2303 1423 (by decide +kernel)) (Block.ok.part holds4_6 0 433 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_5 334 1969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 334 1969 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_4 2230 1497) (Block.part data4_5 0 334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2230 1497 (by decide +kernel)) (Block.ok.part holds4_5 0 334 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_4 424 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 424 1806 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_3 2320 1406) (Block.part data4_4 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2320 1406 (by decide +kernel)) (Block.ok.part holds4_4 0 424 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_3 517 1803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 517 1803 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 2404 1323) (Block.part data4_3 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2404 1323 (by decide +kernel)) (Block.ok.part holds4_3 0 517 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 493 1911)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 493 1911 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2519 1207) (Block.part data4_2 0 493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2519 1207 (by decide +kernel)) (Block.ok.part holds4_2 0 493 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 525 1994)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 525 1994 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2134 1592) (Block.part data4_1 0 525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2134 1592 (by decide +kernel)) (Block.ok.part holds4_1 0 525 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2134 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.part data3_13 417 3343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_13 417 3343 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_12 980 2779) (Block.part data3_13 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 980 2779 (by decide +kernel)) (Block.ok.part holds3_13 0 417 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_11 1424 2335) (Block.part data3_12 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1424 2335 (by decide +kernel)) (Block.ok.part holds3_12 0 980 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 1773 1987) (Block.part data3_11 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1773 1987 (by decide +kernel)) (Block.ok.part holds3_11 0 1424 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 1931 1828) (Block.part data3_10 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1931 1828 (by decide +kernel)) (Block.ok.part holds3_10 0 1773 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 2101 1658) (Block.part data3_9 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2101 1658 (by decide +kernel)) (Block.ok.part holds3_9 0 1931 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 2225 1534) (Block.part data3_8 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2225 1534 (by decide +kernel)) (Block.ok.part holds3_8 0 2101 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2430 1330) (Block.part data3_7 0 2225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2430 1330 (by decide +kernel)) (Block.ok.part holds3_7 0 2225 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2627 1132) (Block.part data3_6 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2627 1132 (by decide +kernel)) (Block.ok.part holds3_6 0 2430 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 2890 869) (Block.part data3_5 0 2627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2890 869 (by decide +kernel)) (Block.ok.part holds3_5 0 2627 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3083 677) (Block.part data3_4 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3083 677 (by decide +kernel)) (Block.ok.part holds3_4 0 2890 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3312 447) (Block.part data3_3 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3312 447 (by decide +kernel)) (Block.ok.part holds3_3 0 3083 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3541 218) (Block.part data3_2 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3541 218 (by decide +kernel)) (Block.ok.part holds3_2 0 3312 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3725 34) (Block.part data3_1 0 3541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3725 34 (by decide +kernel)) (Block.ok.part holds3_1 0 3541 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3725 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_13 3725 200) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3725 200 (by decide +kernel)) holds2_14)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 3586 339) (Block.part data2_13 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3586 339 (by decide +kernel)) (Block.ok.part holds2_13 0 3725 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 3563 362) (Block.part data2_12 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3563 362 (by decide +kernel)) (Block.ok.part holds2_12 0 3586 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 3486 439) (Block.part data2_11 0 3563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3486 439 (by decide +kernel)) (Block.ok.part holds2_11 0 3563 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 3293 632) (Block.part data2_10 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3293 632 (by decide +kernel)) (Block.ok.part holds2_10 0 3486 (by decide +kernel)))
