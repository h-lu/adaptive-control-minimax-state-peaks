module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S005.Data

/-! Terminal root 16. The kernel checks every transition on 161,600 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S005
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

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1458 1591)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1458 1591 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1458 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_1 2465 1282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 2465 1282 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1410 1055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1410 1055 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 157 1253)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 157 1253 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2534 1212) (Block.part data10_1 0 157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2534 1212 (by decide +kernel)) (Block.ok.part holds10_1 0 157 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1310 1224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1310 1224 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1310 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_5 1528 1883)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 1528 1883 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_4 3237 173) (Block.part data9_5 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3237 173 (by decide +kernel)) (Block.ok.part holds9_5 0 1528 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_4 1671 1566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1671 1566 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_4 143 1528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 143 1528 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_3 1880 1530) (Block.part data9_4 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1880 1530 (by decide +kernel)) (Block.ok.part holds9_4 0 143 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 290 1590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 290 1590 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 2155 1255) (Block.part data9_3 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2155 1255 (by decide +kernel)) (Block.ok.part holds9_3 0 290 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 617 1538)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 617 1538 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 2450 960) (Block.part data9_2 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2450 960 (by decide +kernel)) (Block.ok.part holds9_2 0 617 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1029 1421)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1029 1421 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3033 377) (Block.part data9_1 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3033 377 (by decide +kernel)) (Block.ok.part holds9_1 0 1029 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1586 1447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1586 1447 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1586)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1586 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_12 1219 2737)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 1219 2737 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_11 2353 1602) (Block.part data8_12 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2353 1602 (by decide +kernel)) (Block.ok.part holds8_12 0 1219 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_10 3513 443) (Block.part data8_11 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3513 443 (by decide +kernel)) (Block.ok.part holds8_11 0 2353 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.part data8_10 806 2707)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 806 2707 (by decide +kernel))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_9 2178 1777) (Block.part data8_10 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2178 1777 (by decide +kernel)) (Block.ok.part holds8_10 0 806 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_8 3450 506) (Block.part data8_9 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3450 506 (by decide +kernel)) (Block.ok.part holds8_9 0 2178 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_8 799 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 799 2651 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_7 2183 1772) (Block.part data8_8 0 799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2183 1772 (by decide +kernel)) (Block.ok.part holds8_8 0 799 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_6 3485 471) (Block.part data8_7 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3485 471 (by decide +kernel)) (Block.ok.part holds8_7 0 2183 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_6 884 2601)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 884 2601 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_5 2321 1634) (Block.part data8_6 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2321 1634 (by decide +kernel)) (Block.ok.part holds8_6 0 884 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_4 3940 16) (Block.part data8_5 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3940 16 (by decide +kernel)) (Block.ok.part holds8_5 0 2321 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_4 1541 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1541 2399 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_3 3226 729) (Block.part data8_4 0 1541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3226 729 (by decide +kernel)) (Block.ok.part holds8_4 0 1541 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_3 964 2262)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 964 2262 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 2684 1272) (Block.part data8_3 0 964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2684 1272 (by decide +kernel)) (Block.ok.part holds8_3 0 964 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_2 558 2126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 558 2126 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2500 1455) (Block.part data8_2 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2500 1455 (by decide +kernel)) (Block.ok.part holds8_2 0 558 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 488 2012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 488 2012 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2192 1763) (Block.part data8_1 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2192 1763 (by decide +kernel)) (Block.ok.part holds8_1 0 488 (by decide +kernel)))
