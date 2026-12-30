module

public import PeakReview.Proofs.Face17.Part00076

/-! Terminal root 17. The kernel checks every transition on 28,605 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_2 : Block.ok 17 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_3 3001 69) (Block.add data17_4 data17_5))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3001 69 (by decide +kernel)) (Block.ok.add holds17_4 holds17_5))

theorem holds16_1 : Block.ok 17 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 2987 83) (Block.add data17_2 (Block.part data17_3 0 3001)))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2987 83 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 3001 (by decide +kernel))))

theorem holds16_0 : Block.ok 17 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 2987))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 2987 (by decide +kernel)))

theorem holds15_1 : Block.ok 17 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1998 1543) data16_2)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1998 1543 (by decide +kernel)) holds16_2)

theorem holds15_0 : Block.ok 17 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1998))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1998 (by decide +kernel)))

theorem holds14_1 : Block.ok 17 data14_1 :=
  Block.pass (b := (Block.part data15_1 125 3144)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 125 3144 (by decide +kernel))

theorem holds14_0 : Block.ok 17 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 125))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 125 (by decide +kernel)))

theorem holds13_0 : Block.ok 17 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 17 data12_0 :=
  Block.pass (b := data13_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 17 data11_0 :=
  Block.pass (b := data12_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 17 data10_0 :=
  Block.pass (b := data11_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 17 data9_0 :=
  Block.pass (b := data10_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 17 data8_0 :=
  Block.pass (b := data9_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 17 data7_0 :=
  Block.pass (b := data8_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 17 data6_0 :=
  Block.pass (b := data7_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 17 data5_0 :=
  Block.pass (b := data6_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 17 data4_0 :=
  Block.pass (b := data5_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 17 data3_0 :=
  Block.pass (b := data4_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 17 data2_0 :=
  Block.pass (b := data3_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 17 data1_0 :=
  Block.pass (b := data2_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 17 data0_0 :=
  Block.pass (b := data1_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 17 250) :
    verifyTree (termNode 17) 144 (termRoot 17) = true :=
  Block.from_root (v := data0_0) (boundary 17 domain) domain
    (by decide +kernel) holds0_0 h
