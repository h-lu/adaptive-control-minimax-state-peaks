module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S009.Data

/-! Terminal root 16. The kernel checks every transition on 165,225 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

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

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 1102 1469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1102 1469 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 554 548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 554 548 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 554)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 554 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_2 1562 1567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1562 1567 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_2 249 1313)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 249 1313 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_1 2302 827) (Block.part data11_2 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2302 827 (by decide +kernel)) (Block.ok.part holds11_2 0 249 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_1 1260 1042)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1260 1042 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 251 1009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 251 1009 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2220 909) (Block.part data11_1 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2220 909 (by decide +kernel)) (Block.ok.part holds11_1 0 251 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1005 1215)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1005 1215 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1005 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_7 1926 1719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1926 1719 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_7 111 1815)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 111 1815 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_6 1881 1764) (Block.part data10_7 0 111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1881 1764 (by decide +kernel)) (Block.ok.part holds10_7 0 111 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_6 30 1851)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 30 1851 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_5 1777 1868) (Block.part data10_6 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1777 1868 (by decide +kernel)) (Block.ok.part holds10_6 0 30 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_4 3635 10) (Block.part data10_5 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3635 10 (by decide +kernel)) (Block.ok.part holds10_5 0 1777 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_4 1894 1741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1894 1741 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 206 1688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 206 1688 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 2416 1229) (Block.part data10_4 0 206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2416 1229 (by decide +kernel)) (Block.ok.part holds10_4 0 206 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 771 1645)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 771 1645 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 2647 998) (Block.part data10_3 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2647 998 (by decide +kernel)) (Block.ok.part holds10_3 0 771 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 939 1708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 939 1708 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 2729 916) (Block.part data10_2 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2729 916 (by decide +kernel)) (Block.ok.part holds10_2 0 939 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 869 1860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 869 1860 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2947 697) (Block.part data10_1 0 869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2947 697 (by decide +kernel)) (Block.ok.part holds10_1 0 869 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1637 1310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1637 1310 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1637 (by decide +kernel))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_16 1045 2880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 1045 2880 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_15 2056 1868) (Block.part data9_16 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2056 1868 (by decide +kernel)) (Block.ok.part holds9_16 0 1045 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 3012 912) (Block.part data9_15 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3012 912 (by decide +kernel)) (Block.ok.part holds9_15 0 2056 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.part data9_14 147 2865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 147 2865 (by decide +kernel))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_13 1196 2728) (Block.part data9_14 0 147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1196 2728 (by decide +kernel)) (Block.ok.part holds9_14 0 147 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 2342 1582) (Block.part data9_13 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2342 1582 (by decide +kernel)) (Block.ok.part holds9_13 0 1196 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 3487 438) (Block.part data9_12 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3487 438 (by decide +kernel)) (Block.ok.part holds9_12 0 2342 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 640 2847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 640 2847 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 1802 2122) (Block.part data9_11 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1802 2122 (by decide +kernel)) (Block.ok.part holds9_11 0 640 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 3063 861) (Block.part data9_10 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3063 861 (by decide +kernel)) (Block.ok.part holds9_10 0 1802 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 370 2693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 370 2693 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1611 2313) (Block.part data9_9 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1611 2313 (by decide +kernel)) (Block.ok.part holds9_9 0 370 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2881 1043) (Block.part data9_8 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2881 1043 (by decide +kernel)) (Block.ok.part holds9_8 0 1611 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 3900 24) (Block.part data9_7 0 2881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3900 24 (by decide +kernel)) (Block.ok.part holds9_7 0 2881 (by decide +kernel)))
