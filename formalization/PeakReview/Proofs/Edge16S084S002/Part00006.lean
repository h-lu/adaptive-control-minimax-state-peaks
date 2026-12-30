module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S002.Data

/-! Terminal root 16. The kernel checks every transition on 162,638 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1575 1117)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1575 1117 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1575 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_1 2607 1375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2607 1375 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 1279 1328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1279 1328 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 187 1092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 187 1092 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2734 1247) (Block.part data8_1 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2734 1247 (by decide +kernel)) (Block.ok.part holds8_1 0 187 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1249 1485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1249 1485 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1249)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1249 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_5 1479 2083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1479 2083 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_4 2878 683) (Block.part data7_5 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2878 683 (by decide +kernel)) (Block.ok.part holds7_5 0 1479 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_4 894 1984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 894 1984 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_3 2342 1220) (Block.part data7_4 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2342 1220 (by decide +kernel)) (Block.ok.part holds7_4 0 894 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_3 458 1884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 458 1884 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 2291 1270) (Block.part data7_3 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2291 1270 (by decide +kernel)) (Block.ok.part holds7_3 0 458 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 526 1765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 526 1765 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2121 1441) (Block.part data7_2 0 526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2121 1441 (by decide +kernel)) (Block.ok.part holds7_2 0 526 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 177 1944)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 177 1944 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1878 1683) (Block.part data7_1 0 177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1878 1683 (by decide +kernel)) (Block.ok.part holds7_1 0 177 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1878 (by decide +kernel))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.part data6_10 1351 2582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_10 1351 2582 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_9 2540 1393) (Block.part data6_10 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2540 1393 (by decide +kernel)) (Block.ok.part holds6_10 0 1351 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_8 3732 201) (Block.part data6_9 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3732 201 (by decide +kernel)) (Block.ok.part holds6_9 0 2540 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_8 993 2739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_8 993 2739 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_7 2370 1563) (Block.part data6_8 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2370 1563 (by decide +kernel)) (Block.ok.part holds6_8 0 993 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_6 3648 285) (Block.part data6_7 0 2370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3648 285 (by decide +kernel)) (Block.ok.part holds6_7 0 2370 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_6 997 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 997 2651 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 2185 1748) (Block.part data6_6 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2185 1748 (by decide +kernel)) (Block.ok.part holds6_6 0 997 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 3376 557) (Block.part data6_5 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3376 557 (by decide +kernel)) (Block.ok.part holds6_5 0 2185 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_4 793 2583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 793 2583 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 2093 1840) (Block.part data6_4 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2093 1840 (by decide +kernel)) (Block.ok.part holds6_4 0 793 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 3322 611) (Block.part data6_3 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3322 611 (by decide +kernel)) (Block.ok.part holds6_3 0 2093 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_2 578 2744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 578 2744 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1652 2281) (Block.part data6_2 0 578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1652 2281 (by decide +kernel)) (Block.ok.part holds6_2 0 578 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2788 1145) (Block.part data6_1 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2788 1145 (by decide +kernel)) (Block.ok.part holds6_1 0 1652 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2788 (by decide +kernel))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.part data5_15 283 3634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_15 283 3634 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_14 409 3507) (Block.part data5_15 0 283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 409 3507 (by decide +kernel)) (Block.ok.part holds5_15 0 283 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_13 664 3253) (Block.part data5_14 0 409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 664 3253 (by decide +kernel)) (Block.ok.part holds5_14 0 409 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_12 968 2948) (Block.part data5_13 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 968 2948 (by decide +kernel)) (Block.ok.part holds5_13 0 664 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_11 1143 2773) (Block.part data5_12 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1143 2773 (by decide +kernel)) (Block.ok.part holds5_12 0 968 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 1448 2469) (Block.part data5_11 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1448 2469 (by decide +kernel)) (Block.ok.part holds5_11 0 1143 (by decide +kernel)))
