module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S069S004.Data

/-! Terminal root 16. The kernel checks every transition on 165,174 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S004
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

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1281 1083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1281 1083 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1281 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 1830 1748)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1830 1748 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 3324 253) (Block.part data8_1 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3324 253 (by decide +kernel)) (Block.ok.part holds8_1 0 1830 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1440 1884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1440 1884 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1440)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1440 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_3 1464 1840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1464 1840 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 2657 647) (Block.part data7_3 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2657 647 (by decide +kernel)) (Block.ok.part holds7_3 0 1464 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 711 1946)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 711 1946 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 1743 1561) (Block.part data7_2 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1743 1561 (by decide +kernel)) (Block.ok.part holds7_2 0 711 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2948 355) (Block.part data7_1 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2948 355 (by decide +kernel)) (Block.ok.part holds7_1 0 1743 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1472 1476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1472 1476 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1472 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.part data6_6 2117 1699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 2117 1699 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.part data6_6 440 1677)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 440 1677 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_5 2691 1125) (Block.part data6_6 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2691 1125 (by decide +kernel)) (Block.ok.part holds6_6 0 440 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_5 1166 1525)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 1166 1525 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_4 3211 605) (Block.part data6_5 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3211 605 (by decide +kernel)) (Block.ok.part holds6_5 0 1166 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_4 1608 1603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1608 1603 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_3 3547 269) (Block.part data6_4 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3547 269 (by decide +kernel)) (Block.ok.part holds6_4 0 1608 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 1744 1803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1744 1803 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_2 3506 310) (Block.part data6_3 0 1744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3506 310 (by decide +kernel)) (Block.ok.part holds6_3 0 1744 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 1395 2111)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1395 2111 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 3156 660) (Block.part data6_2 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3156 660 (by decide +kernel)) (Block.ok.part holds6_2 0 1395 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 1456 1700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1456 1700 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3512 303) (Block.part data6_1 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3512 303 (by decide +kernel)) (Block.ok.part holds6_1 0 1456 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1843 1669)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1843 1669 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1843 (by decide +kernel))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.part data5_14 178 3754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_14 178 3754 (by decide +kernel))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_13 388 3544) (Block.part data5_14 0 178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 388 3544 (by decide +kernel)) (Block.ok.part holds5_14 0 178 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_12 778 3153) (Block.part data5_13 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 778 3153 (by decide +kernel)) (Block.ok.part holds5_13 0 388 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_11 1369 2563) (Block.part data5_12 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1369 2563 (by decide +kernel)) (Block.ok.part holds5_12 0 778 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_10 2196 1735) (Block.part data5_11 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2196 1735 (by decide +kernel)) (Block.ok.part holds5_11 0 1369 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_9 3066 866) (Block.part data5_10 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3066 866 (by decide +kernel)) (Block.ok.part holds5_10 0 2196 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_9 69 2997)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_9 69 2997 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_8 1298 2633) (Block.part data5_9 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1298 2633 (by decide +kernel)) (Block.ok.part holds5_9 0 69 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_7 2400 1532) (Block.part data5_8 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2400 1532 (by decide +kernel)) (Block.ok.part holds5_8 0 1298 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_6 3532 399) (Block.part data5_7 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3532 399 (by decide +kernel)) (Block.ok.part holds5_7 0 2400 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_6 843 2689)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 843 2689 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 1941 1991) (Block.part data5_6 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1941 1991 (by decide +kernel)) (Block.ok.part holds5_6 0 843 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_4 3041 890) (Block.part data5_5 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3041 890 (by decide +kernel)) (Block.ok.part holds5_5 0 1941 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_4 125 2916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 125 2916 (by decide +kernel))
