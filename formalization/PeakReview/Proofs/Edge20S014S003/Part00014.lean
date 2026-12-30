module

public import PeakReview.Proofs.Edge20S014S003.Part00013

/-! Terminal root 20. The kernel checks every transition on 3,999 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3445)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3445 (by decide +kernel))
