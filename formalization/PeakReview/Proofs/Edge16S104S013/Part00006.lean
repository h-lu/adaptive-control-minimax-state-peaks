module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S013.Data

/-! Terminal root 16. The kernel checks every transition on 160,946 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S013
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
  Block.pass (b := (Block.part data14_0 2366 1660)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 2366 1660 (by decide +kernel))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2366 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 946 1920)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 946 1920 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2036 830) (Block.part data13_1 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2036 830 (by decide +kernel)) (Block.ok.part holds13_1 0 946 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2036 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 1455 2128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1455 2128 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2665 918) (Block.part data12_2 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2665 918 (by decide +kernel)) (Block.ok.part holds12_2 0 1455 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 403 2262)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 403 2262 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1916 1666) (Block.part data12_1 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1916 1666 (by decide +kernel)) (Block.ok.part holds12_1 0 403 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1916 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_4 1992 1424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1992 1424 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_4 94 1898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 94 1898 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 1514 1901) (Block.part data11_4 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1514 1901 (by decide +kernel)) (Block.ok.part holds11_4 0 94 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2579 836) (Block.part data11_3 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2579 836 (by decide +kernel)) (Block.ok.part holds11_3 0 1514 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 507 2072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 507 2072 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2086 1329) (Block.part data11_2 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2086 1329 (by decide +kernel)) (Block.ok.part holds11_2 0 507 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 54 2032)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 54 2032 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1689 1726) (Block.part data11_1 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1689 1726 (by decide +kernel)) (Block.ok.part holds11_1 0 54 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1689)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1689 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_8 2376 1556)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 2376 1556 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_8 996 1380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 996 1380 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_7 3190 741) (Block.part data10_8 0 996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3190 741 (by decide +kernel)) (Block.ok.part holds10_8 0 996 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_7 1566 1624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1566 1624 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_6 3819 112) (Block.part data10_7 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3819 112 (by decide +kernel)) (Block.ok.part holds10_7 0 1566 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_6 2032 1787)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 2032 1787 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_6 226 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 226 1806 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_5 2263 1669) (Block.part data10_6 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2263 1669 (by decide +kernel)) (Block.ok.part holds10_6 0 226 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_5 490 1773)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 490 1773 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_4 2477 1454) (Block.part data10_5 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2477 1454 (by decide +kernel)) (Block.ok.part holds10_5 0 490 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_4 665 1812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 665 1812 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_3 3038 893) (Block.part data10_4 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3038 893 (by decide +kernel)) (Block.ok.part holds10_4 0 665 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_3 1396 1642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1396 1642 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_2 3666 266) (Block.part data10_3 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3666 266 (by decide +kernel)) (Block.ok.part holds10_3 0 1396 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_2 1763 1903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1763 1903 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 120 1643)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 120 1643 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 2414 1517) (Block.part data10_2 0 120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2414 1517 (by decide +kernel)) (Block.ok.part holds10_2 0 120 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 748 1666)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 748 1666 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3054 877) (Block.part data10_1 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3054 877 (by decide +kernel)) (Block.ok.part holds10_1 0 748 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1557 1497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1557 1497 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1557 (by decide +kernel))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.part data9_20 1088 2755)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_20 1088 2755 (by decide +kernel))
