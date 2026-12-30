module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S001.Data

/-! Terminal root 16. The kernel checks every transition on 160,649 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S001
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

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 2459 1252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 2459 1252 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1181 1278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1181 1278 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1181 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_2 1867 1087)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1867 1087 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_2 549 1318)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 549 1318 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 1841 1113) (Block.part data8_2 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1841 1113 (by decide +kernel)) (Block.ok.part holds8_2 0 549 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 317 1524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 317 1524 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2021 933) (Block.part data8_1 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2021 933 (by decide +kernel)) (Block.ok.part holds8_1 0 317 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2021)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2021 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_5 1878 1923)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1878 1923 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_4 3717 84) (Block.part data7_5 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3717 84 (by decide +kernel)) (Block.ok.part holds7_5 0 1878 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_4 1686 2031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1686 2031 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_3 3565 236) (Block.part data7_4 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3565 236 (by decide +kernel)) (Block.ok.part holds7_4 0 1686 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1540 2025)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1540 2025 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 3380 421) (Block.part data7_3 0 1540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3380 421 (by decide +kernel)) (Block.ok.part holds7_3 0 1540 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1564 1816)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1564 1816 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 114 1450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 114 1450 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2348 1453) (Block.part data7_2 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2348 1453 (by decide +kernel)) (Block.ok.part holds7_2 0 114 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 541 1807)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 541 1807 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2187 1613) (Block.part data7_1 0 541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2187 1613 (by decide +kernel)) (Block.ok.part holds7_1 0 541 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2187 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.part data6_11 929 2861)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_11 929 2861 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_10 1848 1941) (Block.part data6_11 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1848 1941 (by decide +kernel)) (Block.ok.part holds6_11 0 929 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_9 2490 1299) (Block.part data6_10 0 1848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2490 1299 (by decide +kernel)) (Block.ok.part holds6_10 0 1848 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 2951 838) (Block.part data6_9 0 2490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2951 838 (by decide +kernel)) (Block.ok.part holds6_9 0 2490 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_7 3442 347) (Block.part data6_8 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3442 347 (by decide +kernel)) (Block.ok.part holds6_8 0 2951 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_7 168 3274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 168 3274 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 896 2893) (Block.part data6_7 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 896 2893 (by decide +kernel)) (Block.ok.part holds6_7 0 168 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 1866 1923) (Block.part data6_6 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1866 1923 (by decide +kernel)) (Block.ok.part holds6_6 0 896 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 2804 985) (Block.part data6_5 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2804 985 (by decide +kernel)) (Block.ok.part holds6_5 0 1866 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_4 272 2532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 272 2532 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 1460 2329) (Block.part data6_4 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1460 2329 (by decide +kernel)) (Block.ok.part holds6_4 0 272 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 2407 1382) (Block.part data6_3 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2407 1382 (by decide +kernel)) (Block.ok.part holds6_3 0 1460 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 3075 714) (Block.part data6_2 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3075 714 (by decide +kernel)) (Block.ok.part holds6_2 0 2407 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3437 352) (Block.part data6_1 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3437 352 (by decide +kernel)) (Block.ok.part holds6_1 0 3075 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3437)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3437 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.part data5_14 301 3637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_14 301 3637 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_13 651 3287) (Block.part data5_14 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 651 3287 (by decide +kernel)) (Block.ok.part holds5_14 0 301 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_12 730 3208) (Block.part data5_13 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 730 3208 (by decide +kernel)) (Block.ok.part holds5_13 0 651 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_11 819 3119) (Block.part data5_12 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 819 3119 (by decide +kernel)) (Block.ok.part holds5_12 0 730 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 835 3102) (Block.part data5_11 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 835 3102 (by decide +kernel)) (Block.ok.part holds5_11 0 819 (by decide +kernel)))
