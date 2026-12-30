module

public import PeakReview.Proofs.Edge16S096S002.Part00013

/-! Terminal root 16. The kernel checks every transition on 36,030 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1269 2637) (Block.part data1_10 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1269 2637 (by decide +kernel)) (Block.ok.part holds1_10 0 2072 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 443 3463) (Block.part data1_9 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 443 3463 (by decide +kernel)) (Block.ok.part holds1_9 0 1269 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 3647 259) (Block.add data1_7 (Block.part data1_8 0 443)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3647 259 (by decide +kernel)) (Block.ok.add holds1_7 (Block.ok.part holds1_8 0 443 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3097 810) (Block.part data1_6 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3097 810 (by decide +kernel)) (Block.ok.part holds1_6 0 3647 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 2563 1343) (Block.part data1_5 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2563 1343 (by decide +kernel)) (Block.ok.part holds1_5 0 3097 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2076 1830) (Block.part data1_4 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2076 1830 (by decide +kernel)) (Block.ok.part holds1_4 0 2563 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1525 2382) (Block.part data1_3 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1525 2382 (by decide +kernel)) (Block.ok.part holds1_3 0 2076 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 744 3162) (Block.part data1_2 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 744 3162 (by decide +kernel)) (Block.ok.part holds1_2 0 1525 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 744 (by decide +kernel)))
