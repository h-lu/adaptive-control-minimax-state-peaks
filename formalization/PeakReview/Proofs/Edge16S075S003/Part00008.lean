module

public import PeakReview.Proofs.Edge16S075S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 33,777 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 274 3751) (Block.part data1_9 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 274 3751 (by decide +kernel)) (Block.ok.part holds1_9 0 195 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 230 3796) (Block.part data1_8 0 274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 230 3796 (by decide +kernel)) (Block.ok.part holds1_8 0 274 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 73 3953) (Block.part data1_7 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 73 3953 (by decide +kernel)) (Block.ok.part holds1_7 0 230 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 35 3991) (Block.part data1_6 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 35 3991 (by decide +kernel)) (Block.ok.part holds1_6 0 73 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3933 93) (Block.add data1_4 (Block.part data1_5 0 35)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3933 93 (by decide +kernel)) (Block.ok.add holds1_4 (Block.ok.part holds1_5 0 35 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3721 305) (Block.part data1_3 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3721 305 (by decide +kernel)) (Block.ok.part holds1_3 0 3933 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3851 175) (Block.part data1_2 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3851 175 (by decide +kernel)) (Block.ok.part holds1_2 0 3721 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3954 71) (Block.part data1_1 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3954 71 (by decide +kernel)) (Block.ok.part holds1_1 0 3851 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3954 (by decide +kernel))
