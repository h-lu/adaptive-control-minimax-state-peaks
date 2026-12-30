module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S005.Data

/-! Terminal root 16. The kernel checks every transition on 162,907 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S005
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

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_0 2674 948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2674 948 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 1728 946)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1728 946 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 903 825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 903 825 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 903 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_3 2499 1282)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 2499 1282 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_3 985 1514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 985 1514 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_2 3024 757) (Block.part data10_3 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3024 757 (by decide +kernel)) (Block.ok.part holds10_3 0 985 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 1193 1831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1193 1831 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_1 3218 563) (Block.part data10_2 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3218 563 (by decide +kernel)) (Block.ok.part holds10_2 0 1193 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1727 1491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1727 1491 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 333 1394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 333 1394 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2797 983) (Block.part data10_1 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2797 983 (by decide +kernel)) (Block.ok.part holds10_1 0 333 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1375 1422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1375 1422 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1375 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_9 1658 2096)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 1658 2096 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_8 3109 644) (Block.part data9_9 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3109 644 (by decide +kernel)) (Block.ok.part holds9_9 0 1658 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_8 710 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 710 2399 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_7 2018 1735) (Block.part data9_8 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2018 1735 (by decide +kernel)) (Block.ok.part holds9_8 0 710 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_6 3065 688) (Block.part data9_7 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3065 688 (by decide +kernel)) (Block.ok.part holds9_7 0 2018 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_6 414 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 414 2651 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 1435 2318) (Block.part data9_6 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1435 2318 (by decide +kernel)) (Block.ok.part holds9_6 0 414 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_4 2770 984) (Block.part data9_5 0 1435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2770 984 (by decide +kernel)) (Block.ok.part holds9_5 0 1435 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 510 2260)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 510 2260 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 2185 1568) (Block.part data9_4 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2185 1568 (by decide +kernel)) (Block.ok.part holds9_4 0 510 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 3692 61) (Block.part data9_3 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3692 61 (by decide +kernel)) (Block.ok.part holds9_3 0 2185 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 1436 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1436 2256 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2906 847) (Block.part data9_2 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2906 847 (by decide +kernel)) (Block.ok.part holds9_2 0 1436 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 652 2254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 652 2254 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2158 1595) (Block.part data9_1 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2158 1595 (by decide +kernel)) (Block.ok.part holds9_1 0 652 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2158 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_15 1149 2778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_15 1149 2778 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_14 2234 1693) (Block.part data8_15 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2234 1693 (by decide +kernel)) (Block.ok.part holds8_15 0 1149 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_13 3318 609) (Block.part data8_14 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3318 609 (by decide +kernel)) (Block.ok.part holds8_14 0 2234 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.part data8_13 440 2878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 440 2878 (by decide +kernel))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_12 1728 2198) (Block.part data8_13 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1728 2198 (by decide +kernel)) (Block.ok.part holds8_13 0 440 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 2626 1301) (Block.part data8_12 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2626 1301 (by decide +kernel)) (Block.ok.part holds8_12 0 1728 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 3334 593) (Block.part data8_11 0 2626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3334 593 (by decide +kernel)) (Block.ok.part holds8_11 0 2626 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_10 399 2935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 399 2935 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_9 1119 2808) (Block.part data8_10 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1119 2808 (by decide +kernel)) (Block.ok.part holds8_10 0 399 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_8 1842 2084) (Block.part data8_9 0 1119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1842 2084 (by decide +kernel)) (Block.ok.part holds8_9 0 1119 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 2650 1277) (Block.part data8_8 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2650 1277 (by decide +kernel)) (Block.ok.part holds8_8 0 1842 (by decide +kernel)))
