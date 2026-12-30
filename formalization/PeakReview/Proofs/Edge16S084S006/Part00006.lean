module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S006.Data

/-! Terminal root 16. The kernel checks every transition on 164,193 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 842 665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 842 665 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 505 337)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 505 337 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 505)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 505 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_2 1941 1428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1941 1428 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_2 764 1177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 764 1177 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_1 2945 423) (Block.part data8_2 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2945 423 (by decide +kernel)) (Block.ok.part holds8_2 0 764 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_1 1686 1259)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1686 1259 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 530 1156)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 530 1156 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_0 2994 374) (Block.part data8_1 0 530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2994 374 (by decide +kernel)) (Block.ok.part holds8_1 0 530 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 2113 881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2113 881 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1107 1006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1107 1006 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1107 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_8 1632 2238)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1632 2238 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_7 3352 517) (Block.part data7_8 0 1632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3352 517 (by decide +kernel)) (Block.ok.part holds7_8 0 1632 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_7 1452 1900)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 1452 1900 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_6 3469 401) (Block.part data7_7 0 1452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3469 401 (by decide +kernel)) (Block.ok.part holds7_7 0 1452 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_6 1665 1804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 1665 1804 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_5 3622 247) (Block.part data7_6 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3622 247 (by decide +kernel)) (Block.ok.part holds7_6 0 1665 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_5 1640 1982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1640 1982 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_4 3448 422) (Block.part data7_5 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3448 422 (by decide +kernel)) (Block.ok.part holds7_5 0 1640 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_4 1439 2009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1439 2009 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_3 3165 704) (Block.part data7_4 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3165 704 (by decide +kernel)) (Block.ok.part holds7_4 0 1439 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1228 1937)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1228 1937 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 3198 672) (Block.part data7_3 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3198 672 (by decide +kernel)) (Block.ok.part holds7_3 0 1228 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1151 2047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1151 2047 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 2985 884) (Block.part data7_2 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2985 884 (by decide +kernel)) (Block.ok.part holds7_2 0 1151 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1184 1801)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1184 1801 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3265 604) (Block.part data7_1 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3265 604 (by decide +kernel)) (Block.ok.part holds7_1 0 1184 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1525 1740)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1525 1740 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1525)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1525 (by decide +kernel))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.part data6_17 556 3373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_17 556 3373 (by decide +kernel))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_16 1041 2888) (Block.part data6_17 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1041 2888 (by decide +kernel)) (Block.ok.part holds6_17 0 556 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_15 1759 2170) (Block.part data6_16 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1759 2170 (by decide +kernel)) (Block.ok.part holds6_16 0 1041 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_14 2667 1262) (Block.part data6_15 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2667 1262 (by decide +kernel)) (Block.ok.part holds6_15 0 1759 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_13 3531 398) (Block.part data6_14 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3531 398 (by decide +kernel)) (Block.ok.part holds6_14 0 2667 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.part data6_13 566 2965)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_13 566 2965 (by decide +kernel))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_12 1468 2461) (Block.part data6_13 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1468 2461 (by decide +kernel)) (Block.ok.part holds6_13 0 566 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_11 2166 1763) (Block.part data6_12 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2166 1763 (by decide +kernel)) (Block.ok.part holds6_12 0 1468 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_10 2801 1128) (Block.part data6_11 0 2166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2801 1128 (by decide +kernel)) (Block.ok.part holds6_11 0 2166 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_9 3415 514) (Block.part data6_10 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3415 514 (by decide +kernel)) (Block.ok.part holds6_10 0 2801 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_9 85 3330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 85 3330 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 871 3058) (Block.part data6_9 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 871 3058 (by decide +kernel)) (Block.ok.part holds6_9 0 85 (by decide +kernel)))
