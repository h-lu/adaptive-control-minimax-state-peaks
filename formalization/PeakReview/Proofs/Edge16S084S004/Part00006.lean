module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S004.Data

/-! Terminal root 16. The kernel checks every transition on 164,018 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S004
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

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 1546 669)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1546 669 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 690 856)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 690 856 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 690 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_2 2397 915)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 2397 915 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_2 1227 1170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1227 1170 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_1 3079 233) (Block.part data8_2 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3079 233 (by decide +kernel)) (Block.ok.part holds8_2 0 1227 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 1593 1486)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1593 1486 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 559 1034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 559 1034 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2829 482) (Block.part data8_1 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2829 482 (by decide +kernel)) (Block.ok.part holds8_1 0 559 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1592 1237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1592 1237 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1592 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_7 2027 1534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 2027 1534 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_7 384 1643)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 384 1643 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_6 2056 1504) (Block.part data7_7 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2056 1504 (by decide +kernel)) (Block.ok.part holds7_7 0 384 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_6 24 2032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 24 2032 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_5 1530 2031) (Block.part data7_6 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1530 2031 (by decide +kernel)) (Block.ok.part holds7_6 0 24 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_4 2988 572) (Block.part data7_5 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2988 572 (by decide +kernel)) (Block.ok.part holds7_5 0 1530 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_4 933 2055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 933 2055 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 2474 1087) (Block.part data7_4 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2474 1087 (by decide +kernel)) (Block.ok.part holds7_4 0 933 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 528 1946)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 528 1946 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2266 1294) (Block.part data7_3 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2266 1294 (by decide +kernel)) (Block.ok.part holds7_3 0 528 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_2 274 1992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 274 1992 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 1656 1905) (Block.part data7_2 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1656 1905 (by decide +kernel)) (Block.ok.part holds7_2 0 274 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2803 757) (Block.part data7_1 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2803 757 (by decide +kernel)) (Block.ok.part holds7_1 0 1656 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2803 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.part data6_13 1480 2494)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_13 1480 2494 (by decide +kernel))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_12 2784 1190) (Block.part data6_13 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2784 1190 (by decide +kernel)) (Block.ok.part holds6_13 0 1480 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_11 3953 21) (Block.part data6_12 0 2784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3953 21 (by decide +kernel)) (Block.ok.part holds6_12 0 2784 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.part data6_11 1101 2852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_11 1101 2852 (by decide +kernel))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_10 2214 1760) (Block.part data6_11 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2214 1760 (by decide +kernel)) (Block.ok.part holds6_11 0 1101 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_9 3373 601) (Block.part data6_10 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3373 601 (by decide +kernel)) (Block.ok.part holds6_10 0 2214 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.part data6_9 406 2967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 406 2967 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_8 1590 2384) (Block.part data6_9 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1590 2384 (by decide +kernel)) (Block.ok.part holds6_9 0 406 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_7 2815 1159) (Block.part data6_8 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2815 1159 (by decide +kernel)) (Block.ok.part holds6_8 0 1590 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_7 123 2692)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 123 2692 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_6 1308 2666) (Block.part data6_7 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1308 2666 (by decide +kernel)) (Block.ok.part holds6_7 0 123 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 2619 1355) (Block.part data6_6 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2619 1355 (by decide +kernel)) (Block.ok.part holds6_6 0 1308 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 3909 65) (Block.part data6_5 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3909 65 (by decide +kernel)) (Block.ok.part holds6_5 0 2619 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_4 1352 2557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1352 2557 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 2722 1252) (Block.part data6_4 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2722 1252 (by decide +kernel)) (Block.ok.part holds6_4 0 1352 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 149 2573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 149 2573 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1433 2541) (Block.part data6_3 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1433 2541 (by decide +kernel)) (Block.ok.part holds6_3 0 149 (by decide +kernel)))
