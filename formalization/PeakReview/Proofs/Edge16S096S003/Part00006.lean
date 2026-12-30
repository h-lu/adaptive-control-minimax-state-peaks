module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096S003.Data

/-! Terminal root 16. The kernel checks every transition on 160,085 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 552 418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 552 418 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 552 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 796 1401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 796 1401 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1516 680) (Block.part data8_1 0 796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1516 680 (by decide +kernel)) (Block.ok.part holds8_1 0 796 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1516)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1516 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_2 2556 1418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 2556 1418 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_2 1371 1185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1371 1185 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 91 1280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 91 1280 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 2691 1283) (Block.part data7_2 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2691 1283 (by decide +kernel)) (Block.ok.part holds7_2 0 91 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1032 1659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1032 1659 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3188 785) (Block.part data7_1 0 1032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3188 785 (by decide +kernel)) (Block.ok.part holds7_1 0 1032 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1497 1691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1497 1691 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1497 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_7 1135 2562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 1135 2562 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_6 2787 910) (Block.part data6_7 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2787 910 (by decide +kernel)) (Block.ok.part holds6_7 0 1135 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_6 735 2052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 735 2052 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_5 2273 1424) (Block.part data6_6 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2273 1424 (by decide +kernel)) (Block.ok.part holds6_6 0 735 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_5 237 2036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 237 2036 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 1889 1807) (Block.part data6_5 0 237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1889 1807 (by decide +kernel)) (Block.ok.part holds6_5 0 237 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 3290 407) (Block.part data6_4 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3290 407 (by decide +kernel)) (Block.ok.part holds6_4 0 1889 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 795 2495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 795 2495 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2048 1649) (Block.part data6_3 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2048 1649 (by decide +kernel)) (Block.ok.part holds6_3 0 795 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3270 427) (Block.part data6_2 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3270 427 (by decide +kernel)) (Block.ok.part holds6_2 0 2048 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 783 2487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 783 2487 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2113 1583) (Block.part data6_1 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2113 1583 (by decide +kernel)) (Block.ok.part holds6_1 0 783 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2113 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.part data5_12 231 3530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_12 231 3530 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_11 641 3120) (Block.part data5_12 0 231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 641 3120 (by decide +kernel)) (Block.ok.part holds5_12 0 231 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_10 1154 2607) (Block.part data5_11 0 641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1154 2607 (by decide +kernel)) (Block.ok.part holds5_11 0 641 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_9 1803 1958) (Block.part data5_10 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1803 1958 (by decide +kernel)) (Block.ok.part holds5_10 0 1154 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_8 2474 1286) (Block.part data5_9 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2474 1286 (by decide +kernel)) (Block.ok.part holds5_9 0 1803 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_7 3157 604) (Block.part data5_8 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3157 604 (by decide +kernel)) (Block.ok.part holds5_8 0 2474 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_7 105 3052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 105 3052 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 970 2791) (Block.part data5_7 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 970 2791 (by decide +kernel)) (Block.ok.part holds5_7 0 105 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 1626 2135) (Block.part data5_6 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1626 2135 (by decide +kernel)) (Block.ok.part holds5_6 0 970 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 2071 1689) (Block.part data5_5 0 1626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2071 1689 (by decide +kernel)) (Block.ok.part holds5_5 0 1626 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 2476 1285) (Block.part data5_4 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2476 1285 (by decide +kernel)) (Block.ok.part holds5_4 0 2071 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2770 991) (Block.part data5_3 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2770 991 (by decide +kernel)) (Block.ok.part holds5_3 0 2476 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2916 845) (Block.part data5_2 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2916 845 (by decide +kernel)) (Block.ok.part holds5_2 0 2770 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3204 556) (Block.part data5_1 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3204 556 (by decide +kernel)) (Block.ok.part holds5_1 0 2916 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3204)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3204 (by decide +kernel))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.part data4_14 311 3714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_14 311 3714 (by decide +kernel))
