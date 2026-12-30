module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S018S000.Data

/-! Terminal root 16. The kernel checks every transition on 62,691 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_0 2160 628)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 2160 628 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_0 1436 724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1436 724 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_0 849 587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 849 587 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 446 403)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 446 403 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 446 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_4 1608 2015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 1608 2015 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_3 3415 208) (Block.part data1_4 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3415 208 (by decide +kernel)) (Block.ok.part holds1_4 0 1608 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_3 1562 1853)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 1562 1853 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_2 3326 296) (Block.part data1_3 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3326 296 (by decide +kernel)) (Block.ok.part holds1_3 0 1562 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.part data1_2 1459 1867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1459 1867 (by decide +kernel))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_1 3468 155) (Block.part data1_2 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3468 155 (by decide +kernel)) (Block.ok.part holds1_2 0 1459 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_1 2006 1462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 2006 1462 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_1 553 1453)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 553 1453 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_0 2569 1053) (Block.part data1_1 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2569 1053 (by decide +kernel)) (Block.ok.part holds1_1 0 553 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_0 1066 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 1066 1503 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 1066)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 1066 (by decide +kernel))
