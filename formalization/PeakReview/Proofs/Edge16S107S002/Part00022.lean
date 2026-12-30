module

public import PeakReview.Proofs.Edge16S107S002.Part00020

/-! Terminal root 16. The kernel checks every transition on 38,044 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 201 3708) (Block.part data1_10 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 201 3708 (by decide +kernel)) (Block.ok.part holds1_10 0 125 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 123 3786) (Block.part data1_9 0 201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 123 3786 (by decide +kernel)) (Block.ok.part holds1_9 0 201 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 174 3735) (Block.part data1_8 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 174 3735 (by decide +kernel)) (Block.ok.part holds1_8 0 123 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 139 3770) (Block.part data1_7 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 139 3770 (by decide +kernel)) (Block.ok.part holds1_7 0 174 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 36 3873) (Block.part data1_6 0 139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 36 3873 (by decide +kernel)) (Block.ok.part holds1_6 0 139 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3791 118) (Block.add data1_4 (Block.part data1_5 0 36)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3791 118 (by decide +kernel)) (Block.ok.add holds1_4 (Block.ok.part holds1_5 0 36 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3603 306) (Block.part data1_3 0 3791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3603 306 (by decide +kernel)) (Block.ok.part holds1_3 0 3791 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3628 281) (Block.part data1_2 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3628 281 (by decide +kernel)) (Block.ok.part holds1_2 0 3603 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3723 186) (Block.part data1_1 0 3628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3723 186 (by decide +kernel)) (Block.ok.part holds1_1 0 3628 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3723 (by decide +kernel))
