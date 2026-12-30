module

public import PeakReview.Proofs.Edge16S107S009.Part00027

/-! Terminal root 16. The kernel checks every transition on 15,217 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 178 3645) (Block.part data1_4 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 178 3645 (by decide +kernel)) (Block.ok.part holds1_4 0 209 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3811 12) (Block.add data1_2 (Block.part data1_3 0 178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3811 12 (by decide +kernel)) (Block.ok.add holds1_2 (Block.ok.part holds1_3 0 178 (by decide +kernel))))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3744 79) (Block.part data1_1 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3744 79 (by decide +kernel)) (Block.ok.part holds1_1 0 3811 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3744 (by decide +kernel))
