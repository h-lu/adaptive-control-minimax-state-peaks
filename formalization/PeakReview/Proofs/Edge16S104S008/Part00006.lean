module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S008.Data

/-! Terminal root 16. The kernel checks every transition on 166,999 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S008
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

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 1471 867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1471 867 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 693 778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 693 778 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 693 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_2 1774 1410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1774 1410 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_2 387 1387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 387 1387 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_1 2437 747) (Block.part data11_2 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2437 747 (by decide +kernel)) (Block.ok.part holds11_2 0 387 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_1 1069 1368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1069 1368 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_0 2957 227) (Block.part data11_1 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2957 227 (by decide +kernel)) (Block.ok.part holds11_1 0 1069 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 1748 1209)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1748 1209 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 747 1001)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 747 1001 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 747 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_7 2284 1648)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 2284 1648 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_7 413 1871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 413 1871 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_6 2315 1617) (Block.part data10_7 0 413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2315 1617 (by decide +kernel)) (Block.ok.part holds10_7 0 413 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_6 440 1875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 440 1875 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_5 2771 1161) (Block.part data10_6 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2771 1161 (by decide +kernel)) (Block.ok.part holds10_6 0 440 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_5 1246 1525)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1246 1525 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_4 3597 334) (Block.part data10_5 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3597 334 (by decide +kernel)) (Block.ok.part holds10_5 0 1246 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_4 1695 1902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1695 1902 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_3 3791 141) (Block.part data10_4 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3791 141 (by decide +kernel)) (Block.ok.part holds10_4 0 1695 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_3 1852 1939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1852 1939 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 127 1725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 127 1725 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 2156 1776) (Block.part data10_3 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2156 1776 (by decide +kernel)) (Block.ok.part holds10_3 0 127 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 421 1735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 421 1735 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 2624 1308) (Block.part data10_2 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2624 1308 (by decide +kernel)) (Block.ok.part holds10_2 0 421 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 811 1813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 811 1813 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3041 890) (Block.part data10_1 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3041 890 (by decide +kernel)) (Block.ok.part holds10_1 0 811 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1480 1561)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1480 1561 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1480 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_17 1482 2479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 1482 2479 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_16 2661 1300) (Block.part data9_17 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2661 1300 (by decide +kernel)) (Block.ok.part holds9_17 0 1482 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_15 3695 266) (Block.part data9_16 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3695 266 (by decide +kernel)) (Block.ok.part holds9_16 0 2661 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_15 588 3107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 588 3107 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 1530 2431) (Block.part data9_15 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1530 2431 (by decide +kernel)) (Block.ok.part holds9_15 0 588 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 2853 1108) (Block.part data9_14 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2853 1108 (by decide +kernel)) (Block.ok.part holds9_14 0 1530 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_13 249 2604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 249 2604 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 1633 2327) (Block.part data9_13 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1633 2327 (by decide +kernel)) (Block.ok.part holds9_13 0 249 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 2969 992) (Block.part data9_12 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2969 992 (by decide +kernel)) (Block.ok.part holds9_12 0 1633 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 334 2635)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 334 2635 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 1635 2326) (Block.part data9_11 0 334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1635 2326 (by decide +kernel)) (Block.ok.part holds9_11 0 334 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 2836 1125) (Block.part data9_10 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2836 1125 (by decide +kernel)) (Block.ok.part holds9_10 0 1635 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 19 2817)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 19 2817 (by decide +kernel))
