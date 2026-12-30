module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S002.Data

/-! Terminal root 16. The kernel checks every transition on 158,818 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S002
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

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 479 673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 479 673 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 479 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 406 1753)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 406 1753 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1092 1067) (Block.part data12_1 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1092 1067 (by decide +kernel)) (Block.ok.part holds12_1 0 406 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1092 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 1116 2286)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1116 2286 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 2422 980) (Block.part data11_2 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2422 980 (by decide +kernel)) (Block.ok.part holds11_2 0 1116 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 579 1843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 579 1843 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2297 1104) (Block.part data11_1 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2297 1104 (by decide +kernel)) (Block.ok.part holds11_1 0 579 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1269 1028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1269 1028 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1269 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_5 739 2658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 739 2658 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 1400 1996) (Block.part data10_5 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1400 1996 (by decide +kernel)) (Block.ok.part holds10_5 0 739 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2480 917) (Block.part data10_4 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2480 917 (by decide +kernel)) (Block.ok.part holds10_4 0 1400 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 168 2312)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 168 2312 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 1262 2134) (Block.part data10_3 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1262 2134 (by decide +kernel)) (Block.ok.part holds10_3 0 168 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 2656 741) (Block.part data10_2 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2656 741 (by decide +kernel)) (Block.ok.part holds10_2 0 1262 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1255 1401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1255 1401 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3196 200) (Block.part data10_1 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3196 200 (by decide +kernel)) (Block.ok.part holds10_1 0 1255 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1570 1626)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1570 1626 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1570)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1570 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_9 680 3153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 680 3153 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_8 1367 2465) (Block.part data9_9 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1367 2465 (by decide +kernel)) (Block.ok.part holds9_9 0 680 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_7 2161 1671) (Block.part data9_8 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2161 1671 (by decide +kernel)) (Block.ok.part holds9_8 0 1367 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_6 3170 663) (Block.part data9_7 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3170 663 (by decide +kernel)) (Block.ok.part holds9_7 0 2161 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_6 473 2697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 473 2697 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 1678 2154) (Block.part data9_6 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1678 2154 (by decide +kernel)) (Block.ok.part holds9_6 0 473 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_4 3052 780) (Block.part data9_5 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3052 780 (by decide +kernel)) (Block.ok.part holds9_5 0 1678 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 549 2503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 549 2503 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 2199 1634) (Block.part data9_4 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2199 1634 (by decide +kernel)) (Block.ok.part holds9_4 0 549 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 3820 12) (Block.part data9_3 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3820 12 (by decide +kernel)) (Block.ok.part holds9_3 0 2199 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 1716 2104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1716 2104 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3114 718) (Block.part data9_2 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3114 718 (by decide +kernel)) (Block.ok.part holds9_2 0 1716 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 658 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 658 2456 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2177 1655) (Block.part data9_1 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2177 1655 (by decide +kernel)) (Block.ok.part holds9_1 0 658 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2177 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.part data8_14 324 3491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 324 3491 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_13 722 3092) (Block.part data8_14 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 722 3092 (by decide +kernel)) (Block.ok.part holds8_14 0 324 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_12 1149 2666) (Block.part data8_13 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1149 2666 (by decide +kernel)) (Block.ok.part holds8_13 0 722 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 1572 2242) (Block.part data8_12 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1572 2242 (by decide +kernel)) (Block.ok.part holds8_12 0 1149 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2040 1775) (Block.part data8_11 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2040 1775 (by decide +kernel)) (Block.ok.part holds8_11 0 1572 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 2516 1298) (Block.part data8_10 0 2040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2516 1298 (by decide +kernel)) (Block.ok.part holds8_10 0 2040 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 3119 696) (Block.part data8_9 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3119 696 (by decide +kernel)) (Block.ok.part holds8_9 0 2516 (by decide +kernel)))
