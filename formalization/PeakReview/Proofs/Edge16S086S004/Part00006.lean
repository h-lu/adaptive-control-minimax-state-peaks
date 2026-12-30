module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S004.Data

/-! Terminal root 16. The kernel checks every transition on 161,972 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S004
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

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_0 3513 504)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 3513 504 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_0 2706 807)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2706 807 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_0 1831 875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1831 875 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 848 983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 848 983 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 299 549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 299 549 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 299 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_5 2036 1733)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 2036 1733 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_5 432 1604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 432 1604 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_4 2413 1356) (Block.part data6_5 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2413 1356 (by decide +kernel)) (Block.ok.part holds6_5 0 432 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_4 542 1871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 542 1871 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_3 2389 1380) (Block.part data6_4 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2389 1380 (by decide +kernel)) (Block.ok.part holds6_4 0 542 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 550 1839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 550 1839 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_2 2518 1251) (Block.part data6_3 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2518 1251 (by decide +kernel)) (Block.ok.part holds6_3 0 550 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 593 1925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 593 1925 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 2475 1294) (Block.part data6_2 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2475 1294 (by decide +kernel)) (Block.ok.part holds6_2 0 593 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 956 1519)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 956 1519 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 3112 656) (Block.part data6_1 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3112 656 (by decide +kernel)) (Block.ok.part holds6_1 0 956 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1578 1534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1578 1534 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1578 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.part data5_12 457 3314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_12 457 3314 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_11 1091 2680) (Block.part data5_12 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1091 2680 (by decide +kernel)) (Block.ok.part holds5_12 0 457 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_10 1660 2111) (Block.part data5_11 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1660 2111 (by decide +kernel)) (Block.ok.part holds5_11 0 1091 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_9 2183 1588) (Block.part data5_10 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2183 1588 (by decide +kernel)) (Block.ok.part holds5_10 0 1660 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 2745 1026) (Block.part data5_9 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2745 1026 (by decide +kernel)) (Block.ok.part holds5_9 0 2183 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 3411 360) (Block.part data5_8 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3411 360 (by decide +kernel)) (Block.ok.part holds5_8 0 2745 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_7 328 3083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 328 3083 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 1046 2724) (Block.part data5_7 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1046 2724 (by decide +kernel)) (Block.ok.part holds5_7 0 328 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 1808 1963) (Block.part data5_6 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1808 1963 (by decide +kernel)) (Block.ok.part holds5_6 0 1046 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 2552 1219) (Block.part data5_5 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2552 1219 (by decide +kernel)) (Block.ok.part holds5_5 0 1808 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 3399 372) (Block.part data5_4 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3399 372 (by decide +kernel)) (Block.ok.part holds5_4 0 2552 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_3 515 2884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 515 2884 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1383 2388) (Block.part data5_3 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1383 2388 (by decide +kernel)) (Block.ok.part holds5_3 0 515 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2092 1679) (Block.part data5_2 0 1383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2092 1679 (by decide +kernel)) (Block.ok.part holds5_2 0 1383 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2862 908) (Block.part data5_1 0 2092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2862 908 (by decide +kernel)) (Block.ok.part holds5_1 0 2092 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2862)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2862 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_14 3652 215) data4_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3652 215 (by decide +kernel)) holds4_15)

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_13 3235 631) (Block.part data4_14 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3235 631 (by decide +kernel)) (Block.ok.part holds4_14 0 3652 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_12 2787 1080) (Block.part data4_13 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2787 1080 (by decide +kernel)) (Block.ok.part holds4_13 0 3235 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_11 2512 1354) (Block.part data4_12 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2512 1354 (by decide +kernel)) (Block.ok.part holds4_12 0 2787 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 2223 1644) (Block.part data4_11 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2223 1644 (by decide +kernel)) (Block.ok.part holds4_11 0 2512 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 1971 1895) (Block.part data4_10 0 2223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1971 1895 (by decide +kernel)) (Block.ok.part holds4_10 0 2223 (by decide +kernel)))
