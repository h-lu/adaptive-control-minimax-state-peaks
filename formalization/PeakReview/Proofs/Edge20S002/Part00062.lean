module

public import PeakReview.Proofs.Edge20S002.Part00055

/-! Terminal root 20. The kernel checks every transition on 160,719 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 465 3504) (Block.part data9_8 0 1215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 465 3504 (by decide +kernel)) (Block.ok.part holds9_8 0 1215 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 3640 329) (Block.add data9_6 (Block.part data9_7 0 465)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3640 329 (by decide +kernel)) (Block.ok.add holds9_6 (Block.ok.part holds9_7 0 465 (by decide +kernel))))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2817 1153) (Block.part data9_5 0 3640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2817 1153 (by decide +kernel)) (Block.ok.part holds9_5 0 3640 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2021 1948) (Block.part data9_4 0 2817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2021 1948 (by decide +kernel)) (Block.ok.part holds9_4 0 2817 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1268 2701) (Block.part data9_3 0 2021))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1268 2701 (by decide +kernel)) (Block.ok.part holds9_3 0 2021 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 586 3383) (Block.part data9_2 0 1268))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 586 3383 (by decide +kernel)) (Block.ok.part holds9_2 0 1268 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 586 (by decide +kernel)))

theorem holds7_11 : Block.ok 20 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_14 2624 1340) data8_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2624 1340 (by decide +kernel)) holds8_15)

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_13 1138 2827) (Block.part data8_14 0 2624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1138 2827 (by decide +kernel)) (Block.ok.part holds8_14 0 2624 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_11 3711 254) (Block.add data8_12 (Block.part data8_13 0 1138)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3711 254 (by decide +kernel)) (Block.ok.add holds8_12 (Block.ok.part holds8_13 0 1138 (by decide +kernel))))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 2346 1618) (Block.part data8_11 0 3711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2346 1618 (by decide +kernel)) (Block.ok.part holds8_11 0 3711 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 1034 2931) (Block.part data8_10 0 2346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1034 2931 (by decide +kernel)) (Block.ok.part holds8_10 0 2346 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_7 3740 224) (Block.add data8_8 (Block.part data8_9 0 1034)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3740 224 (by decide +kernel)) (Block.ok.add holds8_8 (Block.ok.part holds8_9 0 1034 (by decide +kernel))))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2329 1636) (Block.part data8_7 0 3740))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2329 1636 (by decide +kernel)) (Block.ok.part holds8_7 0 3740 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 1042 2922) (Block.part data8_6 0 2329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1042 2922 (by decide +kernel)) (Block.ok.part holds8_6 0 2329 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3653 311) (Block.add data8_4 (Block.part data8_5 0 1042)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3653 311 (by decide +kernel)) (Block.ok.add holds8_4 (Block.ok.part holds8_5 0 1042 (by decide +kernel))))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2443 1522) (Block.part data8_3 0 3653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2443 1522 (by decide +kernel)) (Block.ok.part holds8_3 0 3653 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1220 2744) (Block.part data8_2 0 2443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1220 2744 (by decide +kernel)) (Block.ok.part holds8_2 0 2443 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1220 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_10 1814 2097) data7_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1814 2097 (by decide +kernel)) holds7_11)

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 3672 240) (Block.add data7_9 (Block.part data7_10 0 1814)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3672 240 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 1814 (by decide +kernel))))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 1670 2241) (Block.part data7_8 0 3672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1670 2241 (by decide +kernel)) (Block.ok.part holds7_8 0 3672 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 3618 294) (Block.add data7_6 (Block.part data7_7 0 1670)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3618 294 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 1670 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1625 2286) (Block.part data7_5 0 3618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1625 2286 (by decide +kernel)) (Block.ok.part holds7_5 0 3618 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3659 253) (Block.add data7_3 (Block.part data7_4 0 1625)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3659 253 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 1625 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1780 2131) (Block.part data7_2 0 3659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1780 2131 (by decide +kernel)) (Block.ok.part holds7_2 0 3659 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1780 (by decide +kernel)))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 2676 1312) data6_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2676 1312 (by decide +kernel)) holds6_7)

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 1321 2667) (Block.part data6_6 0 2676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1321 2667 (by decide +kernel)) (Block.ok.part holds6_6 0 2676 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 24 3964) (Block.part data6_5 0 1321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 24 3964 (by decide +kernel)) (Block.ok.part holds6_5 0 1321 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2614 1374) (Block.add data6_3 (Block.part data6_4 0 24)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2614 1374 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 24 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1249 2739) (Block.part data6_2 0 2614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1249 2739 (by decide +kernel)) (Block.ok.part holds6_2 0 2614 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1249 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_4 1790 1709) data5_5)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1790 1709 (by decide +kernel)) holds5_5)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_3 114 3385) (Block.part data5_4 0 1790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 114 3385 (by decide +kernel)) (Block.ok.part holds5_4 0 1790 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1881 1618) (Block.add data5_2 (Block.part data5_3 0 114)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1881 1618 (by decide +kernel)) (Block.ok.add holds5_2 (Block.ok.part holds5_3 0 114 (by decide +kernel))))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1881 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2352 1315) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2352 1315 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1225 2442) (Block.part data4_2 0 2352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1225 2442 (by decide +kernel)) (Block.ok.part holds4_2 0 2352 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1225 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 118 3847)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 118 3847 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 167 3797) (Block.part data3_2 0 118))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 167 3797 (by decide +kernel)) (Block.ok.part holds3_2 0 118 (by decide +kernel)))
