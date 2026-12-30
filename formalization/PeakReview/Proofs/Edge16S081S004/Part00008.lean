module

public import PeakReview.Proofs.Edge16S081S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 33,580 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 1163 2604) (Block.part data1_9 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1163 2604 (by decide +kernel)) (Block.ok.part holds1_9 0 1456 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 716 3051) (Block.part data1_8 0 1163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 716 3051 (by decide +kernel)) (Block.ok.part holds1_8 0 1163 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 507 3260) (Block.part data1_7 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 507 3260 (by decide +kernel)) (Block.ok.part holds1_7 0 716 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 212 3555) (Block.part data1_6 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 212 3555 (by decide +kernel)) (Block.ok.part holds1_6 0 507 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3735 32) (Block.add data1_4 (Block.part data1_5 0 212)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3735 32 (by decide +kernel)) (Block.ok.add holds1_4 (Block.ok.part holds1_5 0 212 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3711 56) (Block.part data1_3 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3711 56 (by decide +kernel)) (Block.ok.part holds1_3 0 3735 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3599 168) (Block.part data1_2 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3599 168 (by decide +kernel)) (Block.ok.part holds1_2 0 3711 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3673 94) (Block.part data1_1 0 3599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3673 94 (by decide +kernel)) (Block.ok.part holds1_1 0 3599 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3673 (by decide +kernel))
