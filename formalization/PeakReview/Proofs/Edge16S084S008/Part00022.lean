module

public import PeakReview.Proofs.Edge16S084S008.Part00020

/-! Terminal root 16. The kernel checks every transition on 45,937 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 378 3586) (Block.part data1_12 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 378 3586 (by decide +kernel)) (Block.ok.part holds1_12 0 192 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 288 3676) (Block.part data1_11 0 378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 288 3676 (by decide +kernel)) (Block.ok.part holds1_11 0 378 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 172 3792) (Block.part data1_10 0 288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 172 3792 (by decide +kernel)) (Block.ok.part holds1_10 0 288 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 54 3910) (Block.part data1_9 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 54 3910 (by decide +kernel)) (Block.ok.part holds1_9 0 172 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 20 3944) (Block.part data1_8 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 20 3944 (by decide +kernel)) (Block.ok.part holds1_8 0 54 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3922 42) (Block.add data1_6 (Block.part data1_7 0 20)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3922 42 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 20 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3889 75) (Block.part data1_5 0 3922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3889 75 (by decide +kernel)) (Block.ok.part holds1_5 0 3922 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_4 33 3856)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_4 33 3856 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3953 11) (Block.add data1_3 (Block.part data1_4 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3953 11 (by decide +kernel)) (Block.ok.add holds1_3 (Block.ok.part holds1_4 0 33 (by decide +kernel))))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_2 29 3924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 29 3924 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 8 3956) (Block.part data1_2 0 29))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 8 3956 (by decide +kernel)) (Block.ok.part holds1_2 0 29 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 8))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 8 (by decide +kernel)))
