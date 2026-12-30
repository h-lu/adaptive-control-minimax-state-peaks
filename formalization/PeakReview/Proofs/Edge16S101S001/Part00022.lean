module

public import PeakReview.Proofs.Edge16S101S001.Part00020

/-! Terminal root 16. The kernel checks every transition on 27,790 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 2203 1632) (Block.part data1_7 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2203 1632 (by decide +kernel)) (Block.ok.part holds1_7 0 2359 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1948 1886) (Block.part data1_6 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1948 1886 (by decide +kernel)) (Block.ok.part holds1_6 0 2203 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1658 2177) (Block.part data1_5 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1658 2177 (by decide +kernel)) (Block.ok.part holds1_5 0 1948 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 1363 2471) (Block.part data1_4 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1363 2471 (by decide +kernel)) (Block.ok.part holds1_4 0 1658 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 975 2860) (Block.part data1_3 0 1363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 975 2860 (by decide +kernel)) (Block.ok.part holds1_3 0 1363 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 488 3346) (Block.part data1_2 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 488 3346 (by decide +kernel)) (Block.ok.part holds1_2 0 975 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 488 (by decide +kernel)))
