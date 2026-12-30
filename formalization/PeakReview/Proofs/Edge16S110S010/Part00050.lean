module

public import PeakReview.Proofs.Edge16S110S010.Part00048

/-! Terminal root 16. The kernel checks every transition on 43,316 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 1251 2535) (Block.part data1_13 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 1251 2535 (by decide +kernel)) (Block.ok.part holds1_13 0 2028 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 352 3435) (Block.part data1_12 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 352 3435 (by decide +kernel)) (Block.ok.part holds1_12 0 1251 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 3223 564) (Block.add data1_10 (Block.part data1_11 0 352)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3223 564 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 352 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 2204 1582) (Block.part data1_9 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2204 1582 (by decide +kernel)) (Block.ok.part holds1_9 0 3223 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 1224 2563) (Block.part data1_8 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1224 2563 (by decide +kernel)) (Block.ok.part holds1_8 0 2204 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 232 3554) (Block.part data1_7 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 232 3554 (by decide +kernel)) (Block.ok.part holds1_7 0 1224 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3138 648) (Block.add data1_5 (Block.part data1_6 0 232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3138 648 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 232 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2107 1680) (Block.part data1_4 0 3138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2107 1680 (by decide +kernel)) (Block.ok.part holds1_4 0 3138 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1425 2361) (Block.part data1_3 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1425 2361 (by decide +kernel)) (Block.ok.part holds1_3 0 2107 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 747 3040) (Block.part data1_2 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 747 3040 (by decide +kernel)) (Block.ok.part holds1_2 0 1425 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 747 (by decide +kernel)))
