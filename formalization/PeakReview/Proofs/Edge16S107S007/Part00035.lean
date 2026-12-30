module

public import PeakReview.Proofs.Edge16S107S007.Part00034

/-! Terminal root 16. The kernel checks every transition on 19,022 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3156 656) (Block.part data1_4 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3156 656 (by decide +kernel)) (Block.ok.part holds1_4 0 3203 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3495 317) (Block.part data1_3 0 3156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3495 317 (by decide +kernel)) (Block.ok.part holds1_3 0 3156 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3767 45) (Block.part data1_2 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3767 45 (by decide +kernel)) (Block.ok.part holds1_2 0 3495 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.part data1_1 49 3718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 49 3718 (by decide +kernel))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 49 (by decide +kernel)))
