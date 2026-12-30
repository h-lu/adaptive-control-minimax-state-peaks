module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S004.Data

/-! Terminal root 16. The kernel checks every transition on 162,360 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1764 1658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1764 1658 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 625 1139)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 625 1139 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 625 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 2022 1771)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 2022 1771 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 97 1925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 97 1925 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 1731 2061) (Block.part data7_2 0 97))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1731 2061 (by decide +kernel)) (Block.ok.part holds7_2 0 97 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3379 413) (Block.part data7_1 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3379 413 (by decide +kernel)) (Block.ok.part holds7_1 0 1731 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1532 1847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1532 1847 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1532 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_5 1106 2330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 1106 2330 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 2131 1305) (Block.part data6_5 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2131 1305 (by decide +kernel)) (Block.ok.part holds6_5 0 1106 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 3049 387) (Block.part data6_4 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3049 387 (by decide +kernel)) (Block.ok.part holds6_4 0 2131 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 304 2745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 304 2745 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 920 2516) (Block.part data6_3 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 920 2516 (by decide +kernel)) (Block.ok.part holds6_3 0 304 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1648 1788) (Block.part data6_2 0 920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1648 1788 (by decide +kernel)) (Block.ok.part holds6_2 0 920 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2436 1000) (Block.part data6_1 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2436 1000 (by decide +kernel)) (Block.ok.part holds6_1 0 1648 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2436 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_7 717 2919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 717 2919 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 1638 1997) (Block.part data5_7 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1638 1997 (by decide +kernel)) (Block.ok.part holds5_7 0 717 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 2401 1234) (Block.part data5_6 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2401 1234 (by decide +kernel)) (Block.ok.part holds5_6 0 1638 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 3207 428) (Block.part data5_5 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3207 428 (by decide +kernel)) (Block.ok.part holds5_5 0 2401 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_4 238 2969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 238 2969 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 734 2902) (Block.part data5_4 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 734 2902 (by decide +kernel)) (Block.ok.part holds5_4 0 238 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1387 2248) (Block.part data5_3 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1387 2248 (by decide +kernel)) (Block.ok.part holds5_3 0 734 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2073 1562) (Block.part data5_2 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2073 1562 (by decide +kernel)) (Block.ok.part holds5_2 0 1387 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2818 817) (Block.part data5_1 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2818 817 (by decide +kernel)) (Block.ok.part holds5_1 0 2073 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2818)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2818 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_9 220 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 220 3598 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 391 3427) (Block.part data4_9 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 391 3427 (by decide +kernel)) (Block.ok.part holds4_9 0 220 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 433 3385) (Block.part data4_8 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 433 3385 (by decide +kernel)) (Block.ok.part holds4_8 0 391 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 553 3265) (Block.part data4_7 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 553 3265 (by decide +kernel)) (Block.ok.part holds4_7 0 433 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 921 2896) (Block.part data4_6 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 921 2896 (by decide +kernel)) (Block.ok.part holds4_6 0 553 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1535 2283) (Block.part data4_5 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1535 2283 (by decide +kernel)) (Block.ok.part holds4_5 0 921 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2049 1769) (Block.part data4_4 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2049 1769 (by decide +kernel)) (Block.ok.part holds4_4 0 1535 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2368 1450) (Block.part data4_3 0 2049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2368 1450 (by decide +kernel)) (Block.ok.part holds4_3 0 2049 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2692 1126) (Block.part data4_2 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2692 1126 (by decide +kernel)) (Block.ok.part holds4_2 0 2368 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3177 640) (Block.part data4_1 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3177 640 (by decide +kernel)) (Block.ok.part holds4_1 0 2692 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3177 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3609 165) data3_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3609 165 (by decide +kernel)) holds3_10)

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3477 297) (Block.part data3_9 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3477 297 (by decide +kernel)) (Block.ok.part holds3_9 0 3609 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3229 545) (Block.part data3_8 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3229 545 (by decide +kernel)) (Block.ok.part holds3_8 0 3477 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 3005 769) (Block.part data3_7 0 3229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3005 769 (by decide +kernel)) (Block.ok.part holds3_7 0 3229 (by decide +kernel)))
