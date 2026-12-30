module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S005.Data

/-! Terminal root 16. The kernel checks every transition on 165,024 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S005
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

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 683 663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 683 663 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 683 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_1 1968 1144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1968 1144 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 561 1407)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 561 1407 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2344 768) (Block.part data11_1 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2344 768 (by decide +kernel)) (Block.ok.part holds11_1 0 561 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1404 940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1404 940 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1404 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 1967 1640)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1967 1640 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 195 1772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 195 1772 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2072 1534) (Block.part data10_4 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2072 1534 (by decide +kernel)) (Block.ok.part holds10_4 0 195 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 207 1865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 207 1865 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 1986 1620) (Block.part data10_3 0 207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1986 1620 (by decide +kernel)) (Block.ok.part holds10_3 0 207 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 276 1710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 276 1710 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2148 1458) (Block.part data10_2 0 276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2148 1458 (by decide +kernel)) (Block.ok.part holds10_2 0 276 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 446 1702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 446 1702 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2131 1475) (Block.part data10_1 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2131 1475 (by decide +kernel)) (Block.ok.part holds10_1 0 446 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2131)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2131 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_9 1684 2345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 1684 2345 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_8 3325 704) (Block.part data9_9 0 1684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3325 704 (by decide +kernel)) (Block.ok.part holds9_9 0 1684 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_8 798 2527)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 798 2527 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_7 2275 1754) (Block.part data9_8 0 798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2275 1754 (by decide +kernel)) (Block.ok.part holds9_8 0 798 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_6 3864 165) (Block.part data9_7 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3864 165 (by decide +kernel)) (Block.ok.part holds9_7 0 2275 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_6 1271 2593)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1271 2593 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 2568 1461) (Block.part data9_6 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2568 1461 (by decide +kernel)) (Block.ok.part holds9_6 0 1271 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_4 3886 143) (Block.part data9_5 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3886 143 (by decide +kernel)) (Block.ok.part holds9_5 0 2568 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 1505 2381)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1505 2381 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3234 795) (Block.part data9_4 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3234 795 (by decide +kernel)) (Block.ok.part holds9_4 0 1505 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 840 2394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 840 2394 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2629 1400) (Block.part data9_3 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2629 1400 (by decide +kernel)) (Block.ok.part holds9_3 0 840 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 180 2449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 180 2449 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1612 2417) (Block.part data9_2 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1612 2417 (by decide +kernel)) (Block.ok.part holds9_2 0 180 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2812 1216) (Block.part data9_1 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2812 1216 (by decide +kernel)) (Block.ok.part holds9_1 0 1612 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2812 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_15 1004 2930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_15 1004 2930 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_14 1923 2010) (Block.part data8_15 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1923 2010 (by decide +kernel)) (Block.ok.part holds8_15 0 1004 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_13 2741 1193) (Block.part data8_14 0 1923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2741 1193 (by decide +kernel)) (Block.ok.part holds8_14 0 1923 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_12 3479 454) (Block.part data8_13 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3479 454 (by decide +kernel)) (Block.ok.part holds8_13 0 2741 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.part data8_12 352 3127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 352 3127 (by decide +kernel))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_11 1219 2714) (Block.part data8_12 0 352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1219 2714 (by decide +kernel)) (Block.ok.part holds8_12 0 352 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_10 2067 1867) (Block.part data8_11 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2067 1867 (by decide +kernel)) (Block.ok.part holds8_11 0 1219 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_9 2823 1110) (Block.part data8_10 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2823 1110 (by decide +kernel)) (Block.ok.part holds8_10 0 2067 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_8 3409 524) (Block.part data8_9 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3409 524 (by decide +kernel)) (Block.ok.part holds8_9 0 2823 (by decide +kernel)))
