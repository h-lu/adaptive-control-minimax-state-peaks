module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S005.Data

/-! Terminal root 20. The kernel checks every transition on 158,852 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.part data13_0 1280 1478)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1280 1478 (by decide +kernel))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1280)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1280 (by decide +kernel))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1977 173) data12_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1977 173 (by decide +kernel)) holds12_1)

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1977)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1977 (by decide +kernel))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.part data11_1 1939 1938)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1939 1938 (by decide +kernel))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3571 305) (Block.part data11_1 0 1939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3571 305 (by decide +kernel)) (Block.ok.part holds11_1 0 1939 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.part data11_0 1738 1833)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1738 1833 (by decide +kernel))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1738)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1738 (by decide +kernel))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.part data10_3 2778 1209)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 2778 1209 (by decide +kernel))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.part data10_3 819 1959)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 819 1959 (by decide +kernel))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 2380 1607) (Block.part data10_3 0 819))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2380 1607 (by decide +kernel)) (Block.ok.part holds10_3 0 819 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.part data10_2 368 2012)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 368 2012 (by decide +kernel))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3021 966) (Block.part data10_2 0 368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3021 966 (by decide +kernel)) (Block.ok.part holds10_2 0 368 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.part data10_1 1093 1928)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1093 1928 (by decide +kernel))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3054 932) (Block.part data10_1 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3054 932 (by decide +kernel)) (Block.ok.part holds10_1 0 1093 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.part data10_0 1186 1868)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1186 1868 (by decide +kernel))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1186)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1186 (by decide +kernel))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.part data9_8 527 3060)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 527 3060 (by decide +kernel))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_7 736 2851) (Block.part data9_8 0 527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 736 2851 (by decide +kernel)) (Block.ok.part holds9_8 0 527 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_6 430 3156) (Block.part data9_7 0 736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 430 3156 (by decide +kernel)) (Block.ok.part holds9_7 0 736 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_5 385 3202) (Block.part data9_6 0 430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 385 3202 (by decide +kernel)) (Block.ok.part holds9_6 0 430 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_4 1261 2325) (Block.part data9_5 0 385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1261 2325 (by decide +kernel)) (Block.ok.part holds9_5 0 385 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 2125 1462) (Block.part data9_4 0 1261))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2125 1462 (by decide +kernel)) (Block.ok.part holds9_4 0 1261 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 2050 1536) (Block.part data9_3 0 2125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2050 1536 (by decide +kernel)) (Block.ok.part holds9_3 0 2125 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2025 1562) (Block.part data9_2 0 2050))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2025 1562 (by decide +kernel)) (Block.ok.part holds9_2 0 2050 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2477 1109) (Block.part data9_1 0 2025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2477 1109 (by decide +kernel)) (Block.ok.part holds9_1 0 2025 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2477)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2477 (by decide +kernel))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 3596 268) data8_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3596 268 (by decide +kernel)) holds8_9)

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 3718 146) (Block.part data8_8 0 3596))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3718 146 (by decide +kernel)) (Block.ok.part holds8_8 0 3596 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3638 227) (Block.part data8_7 0 3718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3638 227 (by decide +kernel)) (Block.ok.part holds8_7 0 3718 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 3732 132) (Block.part data8_6 0 3638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3732 132 (by decide +kernel)) (Block.ok.part holds8_6 0 3638 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.part data8_5 456 3276)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 456 3276 (by decide +kernel))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1433 2431) (Block.part data8_5 0 456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1433 2431 (by decide +kernel)) (Block.ok.part holds8_5 0 456 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1733 2132) (Block.part data8_4 0 1433))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1733 2132 (by decide +kernel)) (Block.ok.part holds8_4 0 1433 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1564 2300) (Block.part data8_3 0 1733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1564 2300 (by decide +kernel)) (Block.ok.part holds8_3 0 1733 (by decide +kernel)))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1734 2130) (Block.part data8_2 0 1564))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1734 2130 (by decide +kernel)) (Block.ok.part holds8_2 0 1564 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2540 1324) (Block.part data8_1 0 1734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2540 1324 (by decide +kernel)) (Block.ok.part holds8_1 0 1734 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2540)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2540 (by decide +kernel))

theorem holds6_10 : Block.ok 20 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 3374 468) data7_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3374 468 (by decide +kernel)) holds7_10)

theorem holds6_9 : Block.ok 20 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 3026 817) (Block.part data7_9 0 3374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3026 817 (by decide +kernel)) (Block.ok.part holds7_9 0 3374 (by decide +kernel)))

theorem holds6_8 : Block.ok 20 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2655 1187) (Block.part data7_8 0 3026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2655 1187 (by decide +kernel)) (Block.ok.part holds7_8 0 3026 (by decide +kernel)))
