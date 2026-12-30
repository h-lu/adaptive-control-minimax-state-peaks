module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S002.Data

/-! Terminal root 16. The kernel checks every transition on 160,358 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 2783 785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2783 785 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1190 1593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1190 1593 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1190)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1190 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 1375 1394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1375 1394 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2676 93) (Block.part data7_2 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2676 93 (by decide +kernel)) (Block.ok.part holds7_2 0 1375 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 810 1866)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 810 1866 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1556 1213) (Block.part data7_1 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1556 1213 (by decide +kernel)) (Block.ok.part holds7_1 0 810 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1556 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_4 1335 2270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1335 2270 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 2746 858) (Block.part data6_4 0 1335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2746 858 (by decide +kernel)) (Block.ok.part holds6_4 0 1335 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 594 2152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 594 2152 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2038 1566) (Block.part data6_3 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2038 1566 (by decide +kernel)) (Block.ok.part holds6_3 0 594 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3175 429) (Block.part data6_2 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3175 429 (by decide +kernel)) (Block.ok.part holds6_2 0 2038 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 845 2330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 845 2330 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2227 1377) (Block.part data6_1 0 845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2227 1377 (by decide +kernel)) (Block.ok.part holds6_1 0 845 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2227 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_7 790 2826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 790 2826 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 1776 1840) (Block.part data5_7 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1776 1840 (by decide +kernel)) (Block.ok.part holds5_7 0 790 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 2848 768) (Block.part data5_6 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2848 768 (by decide +kernel)) (Block.ok.part holds5_6 0 1776 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_5 344 2504)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 344 2504 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1549 2067) (Block.part data5_5 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1549 2067 (by decide +kernel)) (Block.ok.part holds5_5 0 344 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2611 1005) (Block.part data5_4 0 1549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2611 1005 (by decide +kernel)) (Block.ok.part holds5_4 0 1549 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3392 224) (Block.part data5_3 0 2611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3392 224 (by decide +kernel)) (Block.ok.part holds5_3 0 2611 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 519 2873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 519 2873 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1437 2179) (Block.part data5_2 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1437 2179 (by decide +kernel)) (Block.ok.part holds5_2 0 519 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2520 1095) (Block.part data5_1 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2520 1095 (by decide +kernel)) (Block.ok.part holds5_1 0 1437 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2520 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_10 224 3744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 224 3744 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 696 3271) (Block.part data4_10 0 224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 696 3271 (by decide +kernel)) (Block.ok.part holds4_10 0 224 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 974 2994) (Block.part data4_9 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 974 2994 (by decide +kernel)) (Block.ok.part holds4_9 0 696 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 1447 2520) (Block.part data4_8 0 974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1447 2520 (by decide +kernel)) (Block.ok.part holds4_8 0 974 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 2033 1934) (Block.part data4_7 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2033 1934 (by decide +kernel)) (Block.ok.part holds4_7 0 1447 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 2255 1713) (Block.part data4_6 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2255 1713 (by decide +kernel)) (Block.ok.part holds4_6 0 2033 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2440 1527) (Block.part data4_5 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2440 1527 (by decide +kernel)) (Block.ok.part holds4_5 0 2255 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2517 1450) (Block.part data4_4 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2517 1450 (by decide +kernel)) (Block.ok.part holds4_4 0 2440 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3034 934) (Block.part data4_3 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3034 934 (by decide +kernel)) (Block.ok.part holds4_3 0 2517 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3666 301) (Block.part data4_2 0 3034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3666 301 (by decide +kernel)) (Block.ok.part holds4_2 0 3034 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3902 65) (Block.part data4_1 0 3666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3902 65 (by decide +kernel)) (Block.ok.part holds4_1 0 3666 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3902 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 3869 39) data3_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3869 39 (by decide +kernel)) holds3_11)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_10 66 3803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 66 3803 (by decide +kernel))
