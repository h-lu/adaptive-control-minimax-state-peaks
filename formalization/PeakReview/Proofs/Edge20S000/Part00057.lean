module

public import PeakReview.Proofs.Edge20S000.Part00055

/-! Terminal root 20. The kernel checks every transition on 34,732 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2419 1072) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2419 1072 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1291 2200) (Block.part data4_2 0 2419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1291 2200 (by decide +kernel)) (Block.ok.part holds4_2 0 2419 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1291 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 364 3583)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 364 3583 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 517 3430) (Block.part data3_2 0 364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 517 3430 (by decide +kernel)) (Block.ok.part holds3_2 0 364 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 517 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 2025 1441) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2025 1441 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 2025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 2025 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 78 3676)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 78 3676 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 78))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 78 (by decide +kernel)))
