module

public import PeakReview.Proofs.Edge16S037.Part00069

/-! Terminal root 16. The kernel checks every transition on 24,883 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1240 2338) (Block.part data7_2 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1240 2338 (by decide +kernel)) (Block.ok.part holds7_2 0 2457 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1240 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1566 1486) data6_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1566 1486 (by decide +kernel)) holds6_2)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1566 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_1 55 2991)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 55 2991 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 55 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 data4_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 holds4_1)

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds1_0
