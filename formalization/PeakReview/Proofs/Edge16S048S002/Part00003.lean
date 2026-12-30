module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S048S002.Data

/-! Terminal root 16. The kernel checks every transition on 89,831 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_0 3022 630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 3022 630 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 2222 800)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2222 800 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1046 1176)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1046 1176 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1046 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_3 1850 1315)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 1850 1315 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_3 247 1603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 247 1603 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 1734 1430) (Block.part data2_3 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1734 1430 (by decide +kernel)) (Block.ok.part holds2_3 0 247 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 2967 198) (Block.part data2_2 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2967 198 (by decide +kernel)) (Block.ok.part holds2_2 0 1734 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 900 2067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 900 2067 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 1942 1222) (Block.part data2_1 0 900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1942 1222 (by decide +kernel)) (Block.ok.part holds2_1 0 900 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1942)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1942 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_6 2982 957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 2982 957 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_6 1512 1470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_6 1512 1470 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_5 3106 833) (Block.part data1_6 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3106 833 (by decide +kernel)) (Block.ok.part holds1_6 0 1512 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_5 574 2532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 574 2532 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1944 1995) (Block.part data1_5 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1944 1995 (by decide +kernel)) (Block.ok.part holds1_5 0 574 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 3467 472) (Block.part data1_4 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3467 472 (by decide +kernel)) (Block.ok.part holds1_4 0 1944 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_3 939 2528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 939 2528 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_2 2296 1643) (Block.part data1_3 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2296 1643 (by decide +kernel)) (Block.ok.part holds1_3 0 939 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3671 268) (Block.part data1_2 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3671 268 (by decide +kernel)) (Block.ok.part holds1_2 0 2296 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 1130 2541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 1130 2541 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2502 1436) (Block.part data1_1 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2502 1436 (by decide +kernel)) (Block.ok.part holds1_1 0 1130 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2502 (by decide +kernel))
