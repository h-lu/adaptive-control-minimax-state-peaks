module

public import PeakReview.Proofs.Edge16S101S010.Part00034

/-! Terminal root 16. The kernel checks every transition on 39,700 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2429 1454) (Block.part data1_10 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2429 1454 (by decide +kernel)) (Block.ok.part holds1_10 0 2773 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2034 1849) (Block.part data1_9 0 2429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2034 1849 (by decide +kernel)) (Block.ok.part holds1_9 0 2429 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 1745 2137) (Block.part data1_8 0 2034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1745 2137 (by decide +kernel)) (Block.ok.part holds1_8 0 2034 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1618 2265) (Block.part data1_7 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1618 2265 (by decide +kernel)) (Block.ok.part holds1_7 0 1745 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1391 2492) (Block.part data1_6 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1391 2492 (by decide +kernel)) (Block.ok.part holds1_6 0 1618 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1206 2677) (Block.part data1_5 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1206 2677 (by decide +kernel)) (Block.ok.part holds1_5 0 1391 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 890 2992) (Block.part data1_4 0 1206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 890 2992 (by decide +kernel)) (Block.ok.part holds1_4 0 1206 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 657 3226) (Block.part data1_3 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 657 3226 (by decide +kernel)) (Block.ok.part holds1_3 0 890 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 333 3550) (Block.part data1_2 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 333 3550 (by decide +kernel)) (Block.ok.part holds1_2 0 657 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 333 (by decide +kernel)))
