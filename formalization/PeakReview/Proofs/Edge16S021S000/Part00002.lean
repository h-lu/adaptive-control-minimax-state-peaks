module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S021S000.Data

/-! Terminal root 16. The kernel checks every transition on 62,883 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 315 491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 315 491 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 315)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 315 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_1 1401 1433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1401 1433 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_0 2500 334) (Block.part data2_1 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2500 334 (by decide +kernel)) (Block.ok.part holds2_1 0 1401 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 1347 1153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1347 1153 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 484 863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 484 863 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 484 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.part data1_4 1423 1989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 1423 1989 (by decide +kernel))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_3 2557 855) (Block.part data1_4 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2557 855 (by decide +kernel)) (Block.ok.part holds1_4 0 1423 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_3 324 2233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 324 2233 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_2 1673 1739) (Block.part data1_3 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1673 1739 (by decide +kernel)) (Block.ok.part holds1_3 0 324 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.part data1_2 102 1571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 102 1571 (by decide +kernel))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_1 2065 1347) (Block.part data1_2 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2065 1347 (by decide +kernel)) (Block.ok.part holds1_2 0 102 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_1 279 1786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 279 1786 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_0 1943 1468) (Block.part data1_1 0 279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 1943 1468 (by decide +kernel)) (Block.ok.part holds1_1 0 279 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_0 736 1207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 736 1207 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 736)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 736 (by decide +kernel))
