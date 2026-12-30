module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S089S004.Data

/-! Terminal root 16. The kernel checks every transition on 163,359 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1543 1169)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1543 1169 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1543)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1543 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_1 148 2095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 148 2095 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 148 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_1 2314 1713)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 2314 1713 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 1085 1229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1085 1229 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 59 1026)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 59 1026 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3112 914) (Block.part data6_1 0 59))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3112 914 (by decide +kernel)) (Block.ok.part holds6_1 0 59 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1809 1303)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1809 1303 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1809 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.part data5_5 1589 2290)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1589 2290 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_4 3433 445) (Block.part data5_5 0 1589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3433 445 (by decide +kernel)) (Block.ok.part holds5_5 0 1589 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_4 1643 1790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1643 1790 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_3 3789 89) (Block.part data5_4 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3789 89 (by decide +kernel)) (Block.ok.part holds5_4 0 1643 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 2089 1700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 2089 1700 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_3 555 1534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 555 1534 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_2 3011 867) (Block.part data5_3 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3011 867 (by decide +kernel)) (Block.ok.part holds5_3 0 555 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 1536 1475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1536 1475 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 3740 138) (Block.part data5_2 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3740 138 (by decide +kernel)) (Block.ok.part holds5_2 0 1536 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 2231 1509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 2231 1509 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 589 1642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 589 1642 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2492 1386) (Block.part data5_1 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2492 1386 (by decide +kernel)) (Block.ok.part holds5_1 0 589 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2492 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_12 294 3482)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_12 294 3482 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_11 664 3112) (Block.part data4_12 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 664 3112 (by decide +kernel)) (Block.ok.part holds4_12 0 294 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 1057 2719) (Block.part data4_11 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1057 2719 (by decide +kernel)) (Block.ok.part holds4_11 0 664 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 1561 2215) (Block.part data4_10 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1561 2215 (by decide +kernel)) (Block.ok.part holds4_10 0 1057 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 2041 1735) (Block.part data4_9 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2041 1735 (by decide +kernel)) (Block.ok.part holds4_9 0 1561 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 2589 1187) (Block.part data4_8 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2589 1187 (by decide +kernel)) (Block.ok.part holds4_8 0 2041 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 3317 459) (Block.part data4_7 0 2589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3317 459 (by decide +kernel)) (Block.ok.part holds4_7 0 2589 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_6 173 3144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 173 3144 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 729 3047) (Block.part data4_6 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 729 3047 (by decide +kernel)) (Block.ok.part holds4_6 0 173 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1334 2442) (Block.part data4_5 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1334 2442 (by decide +kernel)) (Block.ok.part holds4_5 0 729 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1870 1906) (Block.part data4_4 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1870 1906 (by decide +kernel)) (Block.ok.part holds4_4 0 1334 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2511 1265) (Block.part data4_3 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2511 1265 (by decide +kernel)) (Block.ok.part holds4_3 0 1870 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3064 712) (Block.part data4_2 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3064 712 (by decide +kernel)) (Block.ok.part holds4_2 0 2511 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3655 121) (Block.part data4_1 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3655 121 (by decide +kernel)) (Block.ok.part holds4_1 0 3064 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3655 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_13 3665 253) data3_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 3665 253 (by decide +kernel)) holds3_14)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3378 540) (Block.part data3_13 0 3665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3378 540 (by decide +kernel)) (Block.ok.part holds3_13 0 3665 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3012 906) (Block.part data3_12 0 3378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3012 906 (by decide +kernel)) (Block.ok.part holds3_12 0 3378 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2466 1452) (Block.part data3_11 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2466 1452 (by decide +kernel)) (Block.ok.part holds3_11 0 3012 (by decide +kernel)))
