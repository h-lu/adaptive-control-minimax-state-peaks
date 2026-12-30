module

public import PeakReview.Proofs.Edge16S110S001.Part00013

/-! Terminal root 16. The kernel checks every transition on 31,502 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 3379 362) (Block.part data1_7 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3379 362 (by decide +kernel)) (Block.ok.part holds1_7 0 3490 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3300 442) (Block.part data1_6 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3300 442 (by decide +kernel)) (Block.ok.part holds1_6 0 3379 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3408 334) (Block.part data1_5 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3408 334 (by decide +kernel)) (Block.ok.part holds1_5 0 3300 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3583 159) (Block.part data1_4 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3583 159 (by decide +kernel)) (Block.ok.part holds1_4 0 3408 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.part data1_3 34 3549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 34 3549 (by decide +kernel))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 187 3555) (Block.part data1_3 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 187 3555 (by decide +kernel)) (Block.ok.part holds1_3 0 34 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 178 3564) (Block.part data1_2 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 178 3564 (by decide +kernel)) (Block.ok.part holds1_2 0 187 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 178 (by decide +kernel)))
