module

public import PeakReview.Proofs.Edge16S072S003.Part00013

/-! Terminal root 16. The kernel checks every transition on 48,303 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_11 34 3970)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 34 3970 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 3966 37) (Block.add data1_10 (Block.part data1_11 0 34)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3966 37 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 34 (by decide +kernel))))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3963 40) (Block.part data1_9 0 3966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3963 40 (by decide +kernel)) (Block.ok.part holds1_9 0 3966 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_8 60 3903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 60 3903 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 65 3938) (Block.part data1_8 0 60))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 65 3938 (by decide +kernel)) (Block.ok.part holds1_8 0 60 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 3979 24) (Block.add data1_6 (Block.part data1_7 0 65)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3979 24 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 65 (by decide +kernel))))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 3870 133) (Block.part data1_5 0 3979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3870 133 (by decide +kernel)) (Block.ok.part holds1_5 0 3979 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3728 275) (Block.part data1_4 0 3870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3728 275 (by decide +kernel)) (Block.ok.part holds1_4 0 3870 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3682 321) (Block.part data1_3 0 3728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3682 321 (by decide +kernel)) (Block.ok.part holds1_3 0 3728 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3721 282) (Block.part data1_2 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3721 282 (by decide +kernel)) (Block.ok.part holds1_2 0 3682 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3849 154) (Block.part data1_1 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3849 154 (by decide +kernel)) (Block.ok.part holds1_1 0 3721 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3849 (by decide +kernel))
