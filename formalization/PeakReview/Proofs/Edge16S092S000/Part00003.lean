module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S092S000.Data

/-! Terminal root 16. The kernel checks every transition on 76,911 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 1405 1365)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1405 1365 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 436 969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 436 969 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 436 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 1074 2015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1074 2015 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 2235 854) (Block.part data2_2 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2235 854 (by decide +kernel)) (Block.ok.part holds2_2 0 1074 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 663 1572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 663 1572 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2589 499) (Block.part data2_1 0 663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2589 499 (by decide +kernel)) (Block.ok.part holds2_1 0 663 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 987 1602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 987 1602 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 987 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_5 967 2551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 967 2551 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_4 2187 1331) (Block.part data1_5 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2187 1331 (by decide +kernel)) (Block.ok.part holds1_5 0 967 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_3 3233 284) (Block.part data1_4 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3233 284 (by decide +kernel)) (Block.ok.part holds1_4 0 2187 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_3 922 2311)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 922 2311 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_2 2478 1040) (Block.part data1_3 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2478 1040 (by decide +kernel)) (Block.ok.part holds1_3 0 922 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_2 690 1788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 690 1788 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_1 2424 1094) (Block.part data1_2 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2424 1094 (by decide +kernel)) (Block.ok.part holds1_2 0 690 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_1 670 1754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 670 1754 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_0 2398 1119) (Block.part data1_1 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2398 1119 (by decide +kernel)) (Block.ok.part holds1_1 0 670 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_0 1003 1395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 1003 1395 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 1003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 1003 (by decide +kernel))
