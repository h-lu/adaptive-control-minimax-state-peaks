module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S004.Data

/-! Terminal root 16. The kernel checks every transition on 163,166 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S004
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
  Block.pass (b := (Block.part data11_0 2386 1533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2386 1533 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 844 1542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 844 1542 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 844)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 844 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_2 2172 1758)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 2172 1758 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 429 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 429 1743 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_1 2745 1184) (Block.part data10_2 0 429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2745 1184 (by decide +kernel)) (Block.ok.part holds10_2 0 429 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1354 1391)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1354 1391 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 104 1250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 104 1250 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2708 1221) (Block.part data10_1 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2708 1221 (by decide +kernel)) (Block.ok.part holds10_1 0 104 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1449 1259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1449 1259 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1449 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_7 913 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 913 2618 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 1731 1800) (Block.part data9_7 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1731 1800 (by decide +kernel)) (Block.ok.part holds9_7 0 913 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 2785 745) (Block.part data9_6 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2785 745 (by decide +kernel)) (Block.ok.part holds9_6 0 1731 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_5 336 2449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 336 2449 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 1615 1916) (Block.part data9_5 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1615 1916 (by decide +kernel)) (Block.ok.part holds9_5 0 336 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 2860 671) (Block.part data9_4 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2860 671 (by decide +kernel)) (Block.ok.part holds9_4 0 1615 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 772 2088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 772 2088 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2208 1322) (Block.part data9_3 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2208 1322 (by decide +kernel)) (Block.ok.part holds9_3 0 772 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 124 2084)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 124 2084 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1337 2194) (Block.part data9_2 0 124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1337 2194 (by decide +kernel)) (Block.ok.part holds9_2 0 124 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2393 1137) (Block.part data9_1 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2393 1137 (by decide +kernel)) (Block.ok.part holds9_1 0 1337 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2393 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.part data8_11 1167 2745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 1167 2745 (by decide +kernel))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2020 1892) (Block.part data8_11 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2020 1892 (by decide +kernel)) (Block.ok.part holds8_11 0 1167 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 2920 992) (Block.part data8_10 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2920 992 (by decide +kernel)) (Block.ok.part holds8_10 0 2020 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 3750 161) (Block.part data8_9 0 2920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3750 161 (by decide +kernel)) (Block.ok.part holds8_9 0 2920 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 731 3019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 731 3019 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 1534 2378) (Block.part data8_8 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1534 2378 (by decide +kernel)) (Block.ok.part holds8_8 0 731 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 2483 1429) (Block.part data8_7 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2483 1429 (by decide +kernel)) (Block.ok.part holds8_7 0 1534 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 3535 377) (Block.part data8_6 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3535 377 (by decide +kernel)) (Block.ok.part holds8_6 0 2483 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_5 711 2824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 711 2824 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1957 1954) (Block.part data8_5 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1957 1954 (by decide +kernel)) (Block.ok.part holds8_5 0 711 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 3294 618) (Block.part data8_4 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3294 618 (by decide +kernel)) (Block.ok.part holds8_4 0 1957 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_3 752 2542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 752 2542 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1790 2122) (Block.part data8_3 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1790 2122 (by decide +kernel)) (Block.ok.part holds8_3 0 752 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2665 1247) (Block.part data8_2 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2665 1247 (by decide +kernel)) (Block.ok.part holds8_2 0 1790 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3208 703) (Block.part data8_1 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3208 703 (by decide +kernel)) (Block.ok.part holds8_1 0 2665 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3208)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3208 (by decide +kernel))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.part data7_15 596 3362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_15 596 3362 (by decide +kernel))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_14 1175 2782) (Block.part data7_15 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1175 2782 (by decide +kernel)) (Block.ok.part holds7_15 0 596 (by decide +kernel)))
