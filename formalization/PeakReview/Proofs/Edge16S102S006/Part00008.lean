module

public import PeakReview.Proofs.Edge16S102S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 43,429 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 1233 2789) (Block.part data1_13 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 1233 2789 (by decide +kernel)) (Block.ok.part holds1_13 0 2168 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 235 3787) (Block.part data1_12 0 1233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 235 3787 (by decide +kernel)) (Block.ok.part holds1_12 0 1233 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 3385 637) (Block.add data1_10 (Block.part data1_11 0 235)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3385 637 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 235 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 2459 1562) (Block.part data1_9 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2459 1562 (by decide +kernel)) (Block.ok.part holds1_9 0 3385 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 1433 2589) (Block.part data1_8 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1433 2589 (by decide +kernel)) (Block.ok.part holds1_8 0 2459 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 391 3631) (Block.part data1_7 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 391 3631 (by decide +kernel)) (Block.ok.part holds1_7 0 1433 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3388 634) (Block.add data1_5 (Block.part data1_6 0 391)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3388 634 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 391 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2487 1535) (Block.part data1_4 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2487 1535 (by decide +kernel)) (Block.ok.part holds1_4 0 3388 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1648 2374) (Block.part data1_3 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1648 2374 (by decide +kernel)) (Block.ok.part holds1_3 0 2487 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 876 3146) (Block.part data1_2 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 876 3146 (by decide +kernel)) (Block.ok.part holds1_2 0 1648 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 876 (by decide +kernel)))
