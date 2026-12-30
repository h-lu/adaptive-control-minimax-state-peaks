module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S000.Data

/-! Terminal root 16. The kernel checks every transition on 119,894 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S000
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

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1412 2041)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1412 2041 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1412)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1412 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_1 2240 1697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 2240 1697 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_1 385 1855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 385 1855 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_0 2683 1253) (Block.part data3_1 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2683 1253 (by decide +kernel)) (Block.ok.part holds3_1 0 385 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 1521 1162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1521 1162 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 865 656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 865 656 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 865 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_5 1067 2380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 1067 2380 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 1922 1525) (Block.part data2_5 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1922 1525 (by decide +kernel)) (Block.ok.part holds2_5 0 1067 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 2451 996) (Block.part data2_4 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2451 996 (by decide +kernel)) (Block.ok.part holds2_4 0 1922 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_2 3153 294) (Block.part data2_3 0 2451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3153 294 (by decide +kernel)) (Block.ok.part holds2_3 0 2451 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_2 844 2309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 844 2309 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 2496 951) (Block.part data2_2 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2496 951 (by decide +kernel)) (Block.ok.part holds2_2 0 844 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 695 1801)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 695 1801 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2267 1179) (Block.part data2_1 0 695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2267 1179 (by decide +kernel)) (Block.ok.part holds2_1 0 695 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2267)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2267 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_8 756 3222)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 756 3222 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_7 1619 2358) (Block.part data1_8 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1619 2358 (by decide +kernel)) (Block.ok.part holds1_8 0 756 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_6 2351 1626) (Block.part data1_7 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2351 1626 (by decide +kernel)) (Block.ok.part holds1_7 0 1619 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 3090 887) (Block.part data1_6 0 2351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3090 887 (by decide +kernel)) (Block.ok.part holds1_6 0 2351 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 4 3086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 4 3086 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1110 2867) (Block.part data1_5 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1110 2867 (by decide +kernel)) (Block.ok.part holds1_5 0 4 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2585 1392) (Block.part data1_4 0 1110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2585 1392 (by decide +kernel)) (Block.ok.part holds1_4 0 1110 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 583 2002)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 583 2002 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 2624 1353) (Block.part data1_3 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2624 1353 (by decide +kernel)) (Block.ok.part holds1_3 0 583 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_2 303 2321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 303 2321 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1886 2091) (Block.part data1_2 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1886 2091 (by decide +kernel)) (Block.ok.part holds1_2 0 303 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3065 912) (Block.part data1_1 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3065 912 (by decide +kernel)) (Block.ok.part holds1_1 0 1886 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3065 (by decide +kernel))
