module

public import PeakReview.Proofs.Face21.Part00020

/-! Terminal root 21. The kernel checks every transition on 40,776 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face21
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_1 : Block.ok 21 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1317 2172) (Block.part data19_2 0 2442))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1317 2172 (by decide +kernel)) (Block.ok.part holds19_2 0 2442 (by decide +kernel)))

theorem holds18_0 : Block.ok 21 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1317))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1317 (by decide +kernel)))

theorem holds17_3 : Block.ok 21 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2591 759) data18_4)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2591 759 (by decide +kernel)) holds18_4)

theorem holds17_2 : Block.ok 21 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1789 1560) (Block.part data18_3 0 2591))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1789 1560 (by decide +kernel)) (Block.ok.part holds18_3 0 2591 (by decide +kernel)))

theorem holds17_1 : Block.ok 21 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 909 2441) (Block.part data18_2 0 1789))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 909 2441 (by decide +kernel)) (Block.ok.part holds18_2 0 1789 (by decide +kernel)))

theorem holds17_0 : Block.ok 21 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 909))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 909 (by decide +kernel)))

theorem holds16_1 : Block.ok 21 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_2 143 2582) data17_3)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 143 2582 (by decide +kernel)) holds17_3)

theorem holds16_0 : Block.ok 21 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.add data17_1 (Block.part data17_2 0 143)))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.add holds17_1 (Block.ok.part holds17_2 0 143 (by decide +kernel))))

theorem holds15_1 : Block.ok 21 data15_1 :=
  Block.pass (b := (Block.part data16_1 318 3234)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 318 3234 (by decide +kernel))

theorem holds15_0 : Block.ok 21 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 318))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 318 (by decide +kernel)))

theorem holds14_1 : Block.ok 21 data14_1 :=
  Block.pass (b := (Block.part data15_1 366 2178)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 366 2178 (by decide +kernel))

theorem holds14_0 : Block.ok 21 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 366))) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 366 (by decide +kernel)))

theorem holds13_0 : Block.ok 21 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (boundary 21 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 21 data12_0 :=
  Block.pass (b := data13_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 21 data11_0 :=
  Block.pass (b := data12_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 21 data10_0 :=
  Block.pass (b := data11_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 21 data9_0 :=
  Block.pass (b := data10_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 21 data8_0 :=
  Block.pass (b := data9_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 21 data7_0 :=
  Block.pass (b := data8_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 21 data6_0 :=
  Block.pass (b := data7_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 21 data5_0 :=
  Block.pass (b := data6_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 21 data4_0 :=
  Block.pass (b := data5_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 21 data3_0 :=
  Block.pass (b := data4_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 21 data2_0 :=
  Block.pass (b := data3_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 21 data1_0 :=
  Block.pass (b := data2_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 21 data0_0 :=
  Block.pass (b := data1_0) (boundary 21 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 21 250) :
    verifyTree (termNode 21) 144 (termRoot 21) = true :=
  Block.from_root (v := data0_0) (boundary 21 domain) domain
    (by decide +kernel) holds0_0 h
