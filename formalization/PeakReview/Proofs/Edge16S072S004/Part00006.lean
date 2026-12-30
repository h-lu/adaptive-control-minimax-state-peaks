module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S004.Data

/-! Terminal root 16. The kernel checks every transition on 160,442 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1297 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1297 2106 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1297 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 423 2847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 423 2847 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 1538 1732) (Block.part data10_1 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1538 1732 (by decide +kernel)) (Block.ok.part holds10_1 0 423 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1538)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1538 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 609 3157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 609 3157 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 1655 2110) (Block.part data9_2 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1655 2110 (by decide +kernel)) (Block.ok.part holds9_2 0 609 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3361 404) (Block.part data9_1 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3361 404 (by decide +kernel)) (Block.ok.part holds9_1 0 1655 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1624 1737)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1624 1737 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1624 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_4 1239 2296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1239 2296 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_3 2418 1117) (Block.part data8_4 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2418 1117 (by decide +kernel)) (Block.ok.part holds8_4 0 1239 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_3 152 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 152 2266 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 1580 1955) (Block.part data8_3 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1580 1955 (by decide +kernel)) (Block.ok.part holds8_3 0 152 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_1 3293 242) (Block.part data8_2 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3293 242 (by decide +kernel)) (Block.ok.part holds8_2 0 1580 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 1389 1904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1389 1904 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 3345 190) (Block.part data8_1 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3345 190 (by decide +kernel)) (Block.ok.part holds8_1 0 1389 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1812 1533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1812 1533 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1812 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_8 569 3090)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 569 3090 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_7 1304 2355) (Block.part data7_8 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1304 2355 (by decide +kernel)) (Block.ok.part holds7_8 0 569 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_6 2229 1429) (Block.part data7_7 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2229 1429 (by decide +kernel)) (Block.ok.part holds7_7 0 1304 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_5 3200 459) (Block.part data7_6 0 2229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3200 459 (by decide +kernel)) (Block.ok.part holds7_6 0 2229 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_5 576 2624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 576 2624 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 1785 1873) (Block.part data7_5 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1785 1873 (by decide +kernel)) (Block.ok.part holds7_5 0 576 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 3217 442) (Block.part data7_4 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3217 442 (by decide +kernel)) (Block.ok.part holds7_4 0 1785 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 1061 2156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1061 2156 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2182 1476) (Block.part data7_3 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2182 1476 (by decide +kernel)) (Block.ok.part holds7_3 0 1061 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3370 289) (Block.part data7_2 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3370 289 (by decide +kernel)) (Block.ok.part holds7_2 0 2182 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 1061 2309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1061 2309 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2264 1394) (Block.part data7_1 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2264 1394 (by decide +kernel)) (Block.ok.part holds7_1 0 1061 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2264 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.part data6_12 144 3793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_12 144 3793 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_11 140 3797) (Block.part data6_12 0 144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 140 3797 (by decide +kernel)) (Block.ok.part holds6_12 0 144 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_10 200 3736) (Block.part data6_11 0 140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 200 3736 (by decide +kernel)) (Block.ok.part holds6_11 0 140 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_9 297 3640) (Block.part data6_10 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 297 3640 (by decide +kernel)) (Block.ok.part holds6_10 0 200 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_8 392 3545) (Block.part data6_9 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 392 3545 (by decide +kernel)) (Block.ok.part holds6_9 0 297 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 632 3304) (Block.part data6_8 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 632 3304 (by decide +kernel)) (Block.ok.part holds6_8 0 392 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 927 3010) (Block.part data6_7 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 927 3010 (by decide +kernel)) (Block.ok.part holds6_7 0 632 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 1459 2477) (Block.part data6_6 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1459 2477 (by decide +kernel)) (Block.ok.part holds6_6 0 927 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 2215 1722) (Block.part data6_5 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2215 1722 (by decide +kernel)) (Block.ok.part holds6_5 0 1459 (by decide +kernel)))
