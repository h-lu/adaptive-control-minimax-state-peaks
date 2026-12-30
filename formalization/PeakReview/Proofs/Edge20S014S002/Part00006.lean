module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S002.Data

/-! Terminal root 20. The kernel checks every transition on 161,375 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.part data9_0 1015 645)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1015 645 (by decide +kernel))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1015)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1015 (by decide +kernel))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.part data8_1 1037 1257)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1037 1257 (by decide +kernel))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1786 507) (Block.part data8_1 0 1037))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1786 507 (by decide +kernel)) (Block.ok.part holds8_1 0 1037 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1786)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1786 (by decide +kernel))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.part data7_2 779 2531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 779 2531 (by decide +kernel))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 1747 1563) (Block.part data7_2 0 779))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1747 1563 (by decide +kernel)) (Block.ok.part holds7_2 0 779 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2640 670) (Block.part data7_1 0 1747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2640 670 (by decide +kernel)) (Block.ok.part holds7_1 0 1747 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2640)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2640 (by decide +kernel))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.part data6_3 1196 2826)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1196 2826 (by decide +kernel))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2412 1610) (Block.part data6_3 0 1196))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2412 1610 (by decide +kernel)) (Block.ok.part holds6_3 0 1196 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3665 357) (Block.part data6_2 0 2412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3665 357 (by decide +kernel)) (Block.ok.part holds6_2 0 2412 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.part data6_1 1060 2605)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1060 2605 (by decide +kernel))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2797 1224) (Block.part data6_1 0 1060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2797 1224 (by decide +kernel)) (Block.ok.part holds6_1 0 1060 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2797)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2797 (by decide +kernel))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.part data5_5 477 3320)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 477 3320 (by decide +kernel))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 805 2992) (Block.part data5_5 0 477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 805 2992 (by decide +kernel)) (Block.ok.part holds5_5 0 477 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1294 2502) (Block.part data5_4 0 805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1294 2502 (by decide +kernel)) (Block.ok.part holds5_4 0 805 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1943 1854) (Block.part data5_3 0 1294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1943 1854 (by decide +kernel)) (Block.ok.part holds5_3 0 1294 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2590 1207) (Block.part data5_2 0 1943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2590 1207 (by decide +kernel)) (Block.ok.part holds5_2 0 1943 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3249 547) (Block.part data5_1 0 2590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3249 547 (by decide +kernel)) (Block.ok.part holds5_1 0 2590 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3249)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3249 (by decide +kernel))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.part data4_6 697 3089)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 697 3089 (by decide +kernel))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1377 2408) (Block.part data4_6 0 697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1377 2408 (by decide +kernel)) (Block.ok.part holds4_6 0 697 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1756 2029) (Block.part data4_5 0 1377))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1756 2029 (by decide +kernel)) (Block.ok.part holds4_5 0 1377 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2199 1586) (Block.part data4_4 0 1756))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2199 1586 (by decide +kernel)) (Block.ok.part holds4_4 0 1756 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2904 881) (Block.part data4_3 0 2199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2904 881 (by decide +kernel)) (Block.ok.part holds4_3 0 2199 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3290 495) (Block.part data4_2 0 2904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3290 495 (by decide +kernel)) (Block.ok.part holds4_2 0 2904 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3696 89) (Block.part data4_1 0 3290))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3696 89 (by decide +kernel)) (Block.ok.part holds4_1 0 3290 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3696)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3696 (by decide +kernel))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.part data3_7 561 3338)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 561 3338 (by decide +kernel))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 986 2913) (Block.part data3_7 0 561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 986 2913 (by decide +kernel)) (Block.ok.part holds3_7 0 561 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1467 2431) (Block.part data3_6 0 986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1467 2431 (by decide +kernel)) (Block.ok.part holds3_6 0 986 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1831 2068) (Block.part data3_5 0 1467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1831 2068 (by decide +kernel)) (Block.ok.part holds3_5 0 1467 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 2394 1505) (Block.part data3_4 0 1831))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2394 1505 (by decide +kernel)) (Block.ok.part holds3_4 0 1831 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2891 1007) (Block.part data3_3 0 2394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2891 1007 (by decide +kernel)) (Block.ok.part holds3_3 0 2394 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3136 763) (Block.part data3_2 0 2891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3136 763 (by decide +kernel)) (Block.ok.part holds3_2 0 2891 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3613 285) (Block.part data3_1 0 3136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3613 285 (by decide +kernel)) (Block.ok.part holds3_1 0 3136 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3613)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3613 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.part data2_8 446 3517)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 446 3517 (by decide +kernel))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 862 3100) (Block.part data2_8 0 446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 862 3100 (by decide +kernel)) (Block.ok.part holds2_8 0 446 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1184 2778) (Block.part data2_7 0 862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1184 2778 (by decide +kernel)) (Block.ok.part holds2_7 0 862 (by decide +kernel)))
