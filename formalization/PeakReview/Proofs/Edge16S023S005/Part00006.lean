module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023S005.Data

/-! Terminal root 16. The kernel checks every transition on 161,132 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_0 2113 905)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2113 905 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_0 1434 679)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1434 679 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 956 478)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 956 478 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 441 515)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 441 515 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 441)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 441 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_4 1745 1880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1745 1880 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_3 3375 249) (Block.part data5_4 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3375 249 (by decide +kernel)) (Block.ok.part holds5_4 0 1745 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 1574 1801)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1574 1801 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_2 3497 127) (Block.part data5_3 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3497 127 (by decide +kernel)) (Block.ok.part holds5_3 0 1574 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 1772 1725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1772 1725 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 336 1436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 336 1436 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 2484 1140) (Block.part data5_2 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2484 1140 (by decide +kernel)) (Block.ok.part holds5_2 0 336 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 931 1553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 931 1553 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2771 853) (Block.part data5_1 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2771 853 (by decide +kernel)) (Block.ok.part holds5_1 0 931 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1251 1520)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1251 1520 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1251)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1251 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_10 772 3178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 772 3178 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_9 1631 2318) (Block.part data4_10 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1631 2318 (by decide +kernel)) (Block.ok.part holds4_10 0 772 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_8 2652 1298) (Block.part data4_9 0 1631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2652 1298 (by decide +kernel)) (Block.ok.part holds4_9 0 1631 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 3766 183) (Block.part data4_8 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3766 183 (by decide +kernel)) (Block.ok.part holds4_8 0 2652 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_7 903 2863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 903 2863 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_6 1846 2103) (Block.part data4_7 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1846 2103 (by decide +kernel)) (Block.ok.part holds4_7 0 903 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_5 2761 1189) (Block.part data4_6 0 1846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2761 1189 (by decide +kernel)) (Block.ok.part holds4_6 0 1846 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 3863 86) (Block.part data4_5 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3863 86 (by decide +kernel)) (Block.ok.part holds4_5 0 2761 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_4 1088 2775)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 1088 2775 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 2254 1695) (Block.part data4_4 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2254 1695 (by decide +kernel)) (Block.ok.part holds4_4 0 1088 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 3317 633) (Block.part data4_3 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3317 633 (by decide +kernel)) (Block.ok.part holds4_3 0 2254 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_2 355 2962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 355 2962 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1379 2570) (Block.part data4_2 0 355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1379 2570 (by decide +kernel)) (Block.ok.part holds4_2 0 355 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2719 1230) (Block.part data4_1 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2719 1230 (by decide +kernel)) (Block.ok.part holds4_1 0 1379 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2719 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_13 3696 105) data3_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3696 105 (by decide +kernel)) holds3_14)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_12 3640 161) (Block.part data3_13 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3640 161 (by decide +kernel)) (Block.ok.part holds3_13 0 3696 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_11 3743 58) (Block.part data3_12 0 3640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3743 58 (by decide +kernel)) (Block.ok.part holds3_12 0 3640 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 3795 6) (Block.part data3_11 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3795 6 (by decide +kernel)) (Block.ok.part holds3_11 0 3743 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3769 32) (Block.part data3_10 0 3795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3769 32 (by decide +kernel)) (Block.ok.part holds3_10 0 3795 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3725 76) (Block.part data3_9 0 3769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3725 76 (by decide +kernel)) (Block.ok.part holds3_9 0 3769 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3784 16) (Block.part data3_8 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3784 16 (by decide +kernel)) (Block.ok.part holds3_8 0 3725 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_7 40 3744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 40 3744 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 53 3748) (Block.part data3_7 0 40))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 53 3748 (by decide +kernel)) (Block.ok.part holds3_7 0 40 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3743 58) (Block.add data3_5 (Block.part data3_6 0 53)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3743 58 (by decide +kernel)) (Block.ok.add holds3_5 (Block.ok.part holds3_6 0 53 (by decide +kernel))))
