module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S090S001.Data

/-! Terminal root 16. The kernel checks every transition on 129,023 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090S001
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

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 1783 664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1783 664 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 920 863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 920 863 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 920 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_2 1784 1169)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1784 1169 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 476 1308)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 476 1308 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1699 1254) (Block.part data3_2 0 476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1699 1254 (by decide +kernel)) (Block.ok.part holds3_2 0 476 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 2706 246) (Block.part data3_1 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2706 246 (by decide +kernel)) (Block.ok.part holds3_1 0 1699 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1250 1456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1250 1456 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1250 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_5 1824 2201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 1824 2201 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_4 3511 513) (Block.part data2_5 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3511 513 (by decide +kernel)) (Block.ok.part holds2_5 0 1824 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_4 1250 2261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 1250 2261 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_3 3036 989) (Block.part data2_4 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3036 989 (by decide +kernel)) (Block.ok.part holds2_4 0 1250 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_3 660 2376)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 660 2376 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_2 2587 1437) (Block.part data2_3 0 660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2587 1437 (by decide +kernel)) (Block.ok.part holds2_3 0 660 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_2 142 2445)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 142 2445 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 1997 2028) (Block.part data2_2 0 142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1997 2028 (by decide +kernel)) (Block.ok.part holds2_2 0 142 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 3937 87) (Block.part data2_1 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3937 87 (by decide +kernel)) (Block.ok.part holds2_1 0 1997 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 2065 1872)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2065 1872 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2065 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_10 647 3116)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 647 3116 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_9 1096 2666) (Block.part data1_10 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1096 2666 (by decide +kernel)) (Block.ok.part holds1_10 0 647 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 1553 2210) (Block.part data1_9 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1553 2210 (by decide +kernel)) (Block.ok.part holds1_9 0 1096 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 2081 1681) (Block.part data1_8 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2081 1681 (by decide +kernel)) (Block.ok.part holds1_8 0 1553 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 2673 1089) (Block.part data1_7 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2673 1089 (by decide +kernel)) (Block.ok.part holds1_7 0 2081 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 3279 484) (Block.part data1_6 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3279 484 (by decide +kernel)) (Block.ok.part holds1_6 0 2673 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_5 149 3130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 149 3130 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 774 2988) (Block.part data1_5 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 774 2988 (by decide +kernel)) (Block.ok.part holds1_5 0 149 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1294 2468) (Block.part data1_4 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1294 2468 (by decide +kernel)) (Block.ok.part holds1_4 0 774 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1841 1922) (Block.part data1_3 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1841 1922 (by decide +kernel)) (Block.ok.part holds1_3 0 1294 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2439 1323) (Block.part data1_2 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2439 1323 (by decide +kernel)) (Block.ok.part holds1_2 0 1841 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3182 580) (Block.part data1_1 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3182 580 (by decide +kernel)) (Block.ok.part holds1_1 0 2439 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3182)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3182 (by decide +kernel))
