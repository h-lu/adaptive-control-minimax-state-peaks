module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S002.Data

/-! Terminal root 16. The kernel checks every transition on 159,218 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S002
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

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1054 1847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1054 1847 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1054 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1384 2122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1384 2122 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2920 586) (Block.part data7_1 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2920 586 (by decide +kernel)) (Block.ok.part holds7_1 0 1384 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1123 1797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1123 1797 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1123 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 1361 2632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1361 2632 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 2960 1033) (Block.part data6_3 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2960 1033 (by decide +kernel)) (Block.ok.part holds6_3 0 1361 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 635 2325)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 635 2325 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2430 1563) (Block.part data6_2 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2430 1563 (by decide +kernel)) (Block.ok.part holds6_2 0 635 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 43 2387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 43 2387 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1817 2175) (Block.part data6_1 0 43))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1817 2175 (by decide +kernel)) (Block.ok.part holds6_1 0 43 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1817)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1817 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_6 729 3024)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 729 3024 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 1699 2054) (Block.part data5_6 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1699 2054 (by decide +kernel)) (Block.ok.part holds5_6 0 729 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_4 2967 786) (Block.part data5_5 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2967 786 (by decide +kernel)) (Block.ok.part holds5_5 0 1699 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_4 467 2500)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 467 2500 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 1595 2158) (Block.part data5_4 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1595 2158 (by decide +kernel)) (Block.ok.part holds5_4 0 467 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2677 1076) (Block.part data5_3 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2677 1076 (by decide +kernel)) (Block.ok.part holds5_3 0 1595 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3675 78) (Block.part data5_2 0 2677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3675 78 (by decide +kernel)) (Block.ok.part holds5_2 0 2677 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 1087 2588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1087 2588 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2377 1375) (Block.part data5_1 0 1087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2377 1375 (by decide +kernel)) (Block.ok.part holds5_1 0 1087 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2377 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 3769 166) data4_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3769 166 (by decide +kernel)) holds4_9)

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 3556 380) (Block.part data4_8 0 3769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3556 380 (by decide +kernel)) (Block.ok.part holds4_8 0 3769 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 3526 409) (Block.part data4_7 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3526 409 (by decide +kernel)) (Block.ok.part holds4_7 0 3556 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 3505 430) (Block.part data4_6 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3505 430 (by decide +kernel)) (Block.ok.part holds4_6 0 3526 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 3732 204) (Block.part data4_5 0 3505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3732 204 (by decide +kernel)) (Block.ok.part holds4_5 0 3505 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_4 130 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 130 3602 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 597 3338) (Block.part data4_4 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 597 3338 (by decide +kernel)) (Block.ok.part holds4_4 0 130 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1157 2779) (Block.part data4_3 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1157 2779 (by decide +kernel)) (Block.ok.part holds4_3 0 597 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1960 1975) (Block.part data4_2 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1960 1975 (by decide +kernel)) (Block.ok.part holds4_2 0 1157 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2941 994) (Block.part data4_1 0 1960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2941 994 (by decide +kernel)) (Block.ok.part holds4_1 0 1960 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2941 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3178 658) data3_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3178 658 (by decide +kernel)) holds3_10)

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 2542 1295) (Block.part data3_9 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2542 1295 (by decide +kernel)) (Block.ok.part holds3_9 0 3178 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 2049 1787) (Block.part data3_8 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2049 1787 (by decide +kernel)) (Block.ok.part holds3_8 0 2542 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 1860 1976) (Block.part data3_7 0 2049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1860 1976 (by decide +kernel)) (Block.ok.part holds3_7 0 2049 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 1675 2162) (Block.part data3_6 0 1860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1675 2162 (by decide +kernel)) (Block.ok.part holds3_6 0 1860 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1638 2198) (Block.part data3_5 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1638 2198 (by decide +kernel)) (Block.ok.part holds3_5 0 1675 (by decide +kernel)))
