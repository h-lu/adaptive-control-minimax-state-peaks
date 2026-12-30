module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S003.Data

/-! Terminal root 16. The kernel checks every transition on 162,960 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S003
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
  Block.pass (b := (Block.part data11_0 1047 1180)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1047 1180 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1047 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 2540 1237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 2540 1237 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1271 1269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1271 1269 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3643 133) (Block.part data10_1 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3643 133 (by decide +kernel)) (Block.ok.part holds10_1 0 1271 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 2041 1602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 2041 1602 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2041 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_4 1996 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1996 1822 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 222 1774)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 222 1774 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_3 2296 1522) (Block.part data9_4 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2296 1522 (by decide +kernel)) (Block.ok.part holds9_4 0 222 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 538 1758)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 538 1758 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2514 1304) (Block.part data9_3 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2514 1304 (by decide +kernel)) (Block.ok.part holds9_3 0 538 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 440 2074)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 440 2074 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2199 1619) (Block.part data9_2 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2199 1619 (by decide +kernel)) (Block.ok.part holds9_2 0 440 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 372 1827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 372 1827 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2110 1707) (Block.part data9_1 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2110 1707 (by decide +kernel)) (Block.ok.part holds9_1 0 372 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2110 (by decide +kernel))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_9 1147 2747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 1147 2747 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_8 2397 1496) (Block.part data8_9 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2397 1496 (by decide +kernel)) (Block.ok.part holds8_9 0 1147 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_7 3595 298) (Block.part data8_8 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3595 298 (by decide +kernel)) (Block.ok.part holds8_8 0 2397 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_7 1027 2568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 1027 2568 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_6 2348 1545) (Block.part data8_7 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2348 1545 (by decide +kernel)) (Block.ok.part holds8_7 0 1027 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 3870 23) (Block.part data8_6 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3870 23 (by decide +kernel)) (Block.ok.part holds8_6 0 2348 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_5 1413 2457)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 1413 2457 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 2567 1327) (Block.part data8_5 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2567 1327 (by decide +kernel)) (Block.ok.part holds8_5 0 1413 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3577 316) (Block.part data8_4 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3577 316 (by decide +kernel)) (Block.ok.part holds8_4 0 2567 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 680 2897)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 680 2897 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 1867 2026) (Block.part data8_3 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1867 2026 (by decide +kernel)) (Block.ok.part holds8_3 0 680 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3265 628) (Block.part data8_2 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3265 628 (by decide +kernel)) (Block.ok.part holds8_2 0 1867 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 848 2417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 848 2417 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2297 1596) (Block.part data8_1 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2297 1596 (by decide +kernel)) (Block.ok.part holds8_1 0 848 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2297 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_14 542 3404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_14 542 3404 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 1001 2945) (Block.part data7_14 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1001 2945 (by decide +kernel)) (Block.ok.part holds7_14 0 542 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_12 1399 2547) (Block.part data7_13 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1399 2547 (by decide +kernel)) (Block.ok.part holds7_13 0 1001 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 1927 2019) (Block.part data7_12 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1927 2019 (by decide +kernel)) (Block.ok.part holds7_12 0 1399 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 2612 1334) (Block.part data7_11 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2612 1334 (by decide +kernel)) (Block.ok.part holds7_11 0 1927 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 3178 768) (Block.part data7_10 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3178 768 (by decide +kernel)) (Block.ok.part holds7_10 0 2612 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_9 107 3071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 107 3071 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 883 3063) (Block.part data7_9 0 107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 883 3063 (by decide +kernel)) (Block.ok.part holds7_9 0 107 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 1609 2337) (Block.part data7_8 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1609 2337 (by decide +kernel)) (Block.ok.part holds7_8 0 883 (by decide +kernel)))
