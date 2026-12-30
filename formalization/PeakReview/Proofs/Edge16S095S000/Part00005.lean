module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S095S000.Data

/-! Terminal root 16. The kernel checks every transition on 116,175 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1104 1468)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1104 1468 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1104 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 703 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 703 2225 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1397 1531) (Block.part data4_1 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1397 1531 (by decide +kernel)) (Block.ok.part holds4_1 0 703 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1397 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 204 2708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 204 2708 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 29 2883) (Block.part data3_2 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 29 2883 (by decide +kernel)) (Block.ok.part holds3_2 0 204 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 602 2310) (Block.part data3_1 0 29))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 602 2310 (by decide +kernel)) (Block.ok.part holds3_1 0 29 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 602 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_3 1309 2513)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1309 2513 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_2 2799 1022) (Block.part data2_3 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2799 1022 (by decide +kernel)) (Block.ok.part holds2_3 0 1309 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_1 3812 9) (Block.part data2_2 0 2799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3812 9 (by decide +kernel)) (Block.ok.part holds2_2 0 2799 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_1 1170 2642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1170 2642 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_0 3068 753) (Block.part data2_1 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3068 753 (by decide +kernel)) (Block.ok.part holds2_1 0 1170 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_0 1906 1162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1906 1162 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1206 700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1206 700 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 587 619)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 587 619 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 587 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_8 401 3224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 401 3224 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_7 1216 2409) (Block.part data1_8 0 401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1216 2409 (by decide +kernel)) (Block.ok.part holds1_8 0 401 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_6 2056 1569) (Block.part data1_7 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2056 1569 (by decide +kernel)) (Block.ok.part holds1_7 0 1216 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 2468 1157) (Block.part data1_6 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2468 1157 (by decide +kernel)) (Block.ok.part holds1_6 0 2056 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_4 2927 698) (Block.part data1_5 0 2468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2927 698 (by decide +kernel)) (Block.ok.part holds1_5 0 2468 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_4 136 2791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 136 2791 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 1709 1916) (Block.part data1_4 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1709 1916 (by decide +kernel)) (Block.ok.part holds1_4 0 136 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 103 1606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 103 1606 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 1993 1632) (Block.part data1_3 0 103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1993 1632 (by decide +kernel)) (Block.ok.part holds1_3 0 103 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 214 1779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 214 1779 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1609 2016) (Block.part data1_2 0 214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1609 2016 (by decide +kernel)) (Block.ok.part holds1_2 0 214 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2552 1072) (Block.part data1_1 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2552 1072 (by decide +kernel)) (Block.ok.part holds1_1 0 1609 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2552 (by decide +kernel))
