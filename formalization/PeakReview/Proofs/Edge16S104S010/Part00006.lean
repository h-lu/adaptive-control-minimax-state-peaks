module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S010.Data

/-! Terminal root 16. The kernel checks every transition on 163,230 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.part data14_0 1490 1723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 1490 1723 (by decide +kernel))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1490 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 681 1557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 681 1557 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 1511 727) (Block.part data13_1 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 1511 727 (by decide +kernel)) (Block.ok.part holds13_1 0 681 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1511 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 959 1988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 959 1988 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2178 769) (Block.part data12_2 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2178 769 (by decide +kernel)) (Block.ok.part holds12_2 0 959 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 631 1547)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 631 1547 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2088 859) (Block.part data12_1 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2088 859 (by decide +kernel)) (Block.ok.part holds12_1 0 631 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2088 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_4 904 2333)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 904 2333 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 1970 1266) (Block.part data11_4 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1970 1266 (by decide +kernel)) (Block.ok.part holds11_4 0 904 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 52 1918)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 52 1918 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 1489 1747) (Block.part data11_3 0 52))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1489 1747 (by decide +kernel)) (Block.ok.part holds11_3 0 52 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 74 1415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 74 1415 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2101 1135) (Block.part data11_2 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2101 1135 (by decide +kernel)) (Block.ok.part holds11_2 0 74 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 485 1616)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 485 1616 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1891 1345) (Block.part data11_1 0 485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1891 1345 (by decide +kernel)) (Block.ok.part holds11_1 0 485 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1891 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_8 1630 2143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 1630 2143 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_7 3349 424) (Block.part data10_8 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3349 424 (by decide +kernel)) (Block.ok.part holds10_8 0 1630 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_7 1318 2031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1318 2031 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_6 3145 627) (Block.part data10_7 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3145 627 (by decide +kernel)) (Block.ok.part holds10_7 0 1318 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_6 1217 1928)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1217 1928 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_5 2871 902) (Block.part data10_6 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2871 902 (by decide +kernel)) (Block.ok.part holds10_6 0 1217 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_5 1008 1863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1008 1863 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_4 3282 490) (Block.part data10_5 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3282 490 (by decide +kernel)) (Block.ok.part holds10_5 0 1008 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_4 1844 1438)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1844 1438 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 496 1348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 496 1348 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 2887 886) (Block.part data10_4 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2887 886 (by decide +kernel)) (Block.ok.part holds10_4 0 496 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 1528 1359)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1528 1359 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 3624 148) (Block.part data10_3 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3624 148 (by decide +kernel)) (Block.ok.part holds10_3 0 1528 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 1734 1890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1734 1890 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3642 131) (Block.part data10_2 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3642 131 (by decide +kernel)) (Block.ok.part holds10_2 0 1734 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1598 2044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1598 2044 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3544 228) (Block.part data10_1 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3544 228 (by decide +kernel)) (Block.ok.part holds10_1 0 1598 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1660 1884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1660 1884 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1660)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1660 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_18 1127 2765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_18 1127 2765 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_17 2329 1563) (Block.part data9_18 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2329 1563 (by decide +kernel)) (Block.ok.part holds9_18 0 1127 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_16 3341 551) (Block.part data9_17 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3341 551 (by decide +kernel)) (Block.ok.part holds9_17 0 2329 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.part data9_16 633 2708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 633 2708 (by decide +kernel))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_15 1808 2084) (Block.part data9_16 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1808 2084 (by decide +kernel)) (Block.ok.part holds9_16 0 633 (by decide +kernel)))
