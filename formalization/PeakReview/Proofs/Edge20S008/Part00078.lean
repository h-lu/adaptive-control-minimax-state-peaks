module

public import PeakReview.Proofs.Edge20S008.Part00076

/-! Terminal root 20. The kernel checks every transition on 41,182 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 2319 927) (Block.add data5_2 (Block.part data5_3 0 1231)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2319 927 (by decide +kernel)) (Block.ok.add holds5_2 (Block.ok.part holds5_3 0 1231 (by decide +kernel))))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 2319))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 2319 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.part data4_2 49 3978)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 49 3978 (by decide +kernel))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 85 3942) (Block.part data4_2 0 49))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 85 3942 (by decide +kernel)) (Block.ok.part holds4_2 0 49 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 85))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 85 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 124 3555)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 124 3555 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 72 3606) (Block.part data3_2 0 124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 72 3606 (by decide +kernel)) (Block.ok.part holds3_2 0 124 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 72))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 72 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1450 1794) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1450 1794 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1450 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3686 2) data1_1)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3686 2 (by decide +kernel)) holds1_1)

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3686)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3686 (by decide +kernel))
