module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S009.Data

/-! Terminal root 16. The kernel checks every transition on 162,330 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 2393 1189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2393 1189 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1311 1082)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1311 1082 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1311)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1311 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 1560 1609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1560 1609 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 81 1479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 81 1479 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 1648 1520) (Block.part data10_2 0 81))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1648 1520 (by decide +kernel)) (Block.ok.part holds10_2 0 81 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 492 1156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 492 1156 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2782 386) (Block.part data10_1 0 492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2782 386 (by decide +kernel)) (Block.ok.part holds10_1 0 492 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1533 1249)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1533 1249 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1533 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_6 2148 1626)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 2148 1626 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_6 372 1776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 372 1776 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_5 2444 1330) (Block.part data9_6 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2444 1330 (by decide +kernel)) (Block.ok.part holds9_6 0 372 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_5 477 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 477 1967 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_4 2160 1614) (Block.part data9_5 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2160 1614 (by decide +kernel)) (Block.ok.part holds9_5 0 477 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_4 196 1964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 196 1964 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_3 2087 1686) (Block.part data9_4 0 196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2087 1686 (by decide +kernel)) (Block.ok.part holds9_4 0 196 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 559 1528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 559 1528 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 2824 950) (Block.part data9_3 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2824 950 (by decide +kernel)) (Block.ok.part holds9_3 0 559 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 1276 1548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1276 1548 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 3430 344) (Block.part data9_2 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3430 344 (by decide +kernel)) (Block.ok.part holds9_2 0 1276 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1719 1711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1719 1711 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3669 104) (Block.part data9_1 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3669 104 (by decide +kernel)) (Block.ok.part holds9_1 0 1719 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1932 1737)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1932 1737 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1932 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.part data8_14 1584 2331)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 1584 2331 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_13 3070 844) (Block.part data8_14 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3070 844 (by decide +kernel)) (Block.ok.part holds8_14 0 1584 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_13 592 2478)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 592 2478 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_12 2063 1851) (Block.part data8_13 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 2063 1851 (by decide +kernel)) (Block.ok.part holds8_13 0 592 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_11 3533 382) (Block.part data8_12 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3533 382 (by decide +kernel)) (Block.ok.part holds8_12 0 2063 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_11 1073 2460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 1073 2460 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_10 2585 1329) (Block.part data8_11 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2585 1329 (by decide +kernel)) (Block.ok.part holds8_11 0 1073 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_10 152 2433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 152 2433 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 1520 2394) (Block.part data8_10 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1520 2394 (by decide +kernel)) (Block.ok.part holds8_10 0 152 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 2840 1075) (Block.part data8_9 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2840 1075 (by decide +kernel)) (Block.ok.part holds8_9 0 1520 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 150 2690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 150 2690 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 1367 2547) (Block.part data8_8 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1367 2547 (by decide +kernel)) (Block.ok.part holds8_8 0 150 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 2660 1254) (Block.part data8_7 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2660 1254 (by decide +kernel)) (Block.ok.part holds8_7 0 1367 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_6 123 2537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 123 2537 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 1273 2642) (Block.part data8_6 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1273 2642 (by decide +kernel)) (Block.ok.part holds8_6 0 123 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 2452 1462) (Block.part data8_5 0 1273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2452 1462 (by decide +kernel)) (Block.ok.part holds8_5 0 1273 (by decide +kernel)))
