module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face11.Data

/-! Terminal root 11. The kernel checks every transition on 57,581 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face11
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 11 := .inl (by decide)

theorem holds34_0 : Block.ok 11 data34_0 :=
  Block.pass (b := Block.empty) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 11 data33_0 :=
  Block.pass (b := data34_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 11 data32_0 :=
  Block.pass (b := data33_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 11 data31_0 :=
  Block.pass (b := data32_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 11 data30_0 :=
  Block.pass (b := data31_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 11 data29_0 :=
  Block.pass (b := data30_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 11 data28_0 :=
  Block.pass (b := data29_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 11 data27_0 :=
  Block.pass (b := data28_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 11 data26_0 :=
  Block.pass (b := data27_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 11 data25_0 :=
  Block.pass (b := data26_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 11 data24_0 :=
  Block.pass (b := data25_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 11 data23_0 :=
  Block.pass (b := data24_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_1 : Block.ok 11 data22_1 :=
  Block.pass (b := (Block.part data23_0 1880 1688)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1880 1688 (by decide +kernel))

theorem holds22_0 : Block.ok 11 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1880)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1880 (by decide +kernel))

theorem holds21_1 : Block.ok 11 data21_1 :=
  Block.pass (b := (Block.part data22_1 116 2554)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 116 2554 (by decide +kernel))

theorem holds21_0 : Block.ok 11 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 116))) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 116 (by decide +kernel)))

theorem holds20_1 : Block.ok 11 data20_1 :=
  Block.pass (b := (Block.part data21_1 39 3091)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 39 3091 (by decide +kernel))

theorem holds20_0 : Block.ok 11 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 39))) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 39 (by decide +kernel)))

theorem holds19_1 : Block.ok 11 data19_1 :=
  Block.pass (b := (Block.part data20_1 54 3128)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 54 3128 (by decide +kernel))

theorem holds19_0 : Block.ok 11 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 54))) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 54 (by decide +kernel)))

theorem holds18_1 : Block.ok 11 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2815 21) data19_1)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2815 21 (by decide +kernel)) holds19_1)

theorem holds18_0 : Block.ok 11 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2815)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2815 (by decide +kernel))

theorem holds17_0 : Block.ok 11 data17_0 :=
  Block.pass (b := (Block.add data18_0 data18_1)) (boundary 11 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 holds18_1)

theorem holds16_0 : Block.ok 11 data16_0 :=
  Block.pass (b := data17_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 11 data15_0 :=
  Block.pass (b := data16_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 11 data14_0 :=
  Block.pass (b := data15_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 11 data13_0 :=
  Block.pass (b := data14_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 11 data12_0 :=
  Block.pass (b := data13_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 11 data11_0 :=
  Block.pass (b := data12_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 11 data10_0 :=
  Block.pass (b := data11_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 11 data9_0 :=
  Block.pass (b := data10_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 11 data8_0 :=
  Block.pass (b := data9_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 11 data7_0 :=
  Block.pass (b := data8_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 11 data6_0 :=
  Block.pass (b := data7_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 11 data5_0 :=
  Block.pass (b := data6_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 11 data4_0 :=
  Block.pass (b := data5_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 11 data3_0 :=
  Block.pass (b := data4_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 11 data2_0 :=
  Block.pass (b := data3_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 11 data1_0 :=
  Block.pass (b := data2_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 11 data0_0 :=
  Block.pass (b := data1_0) (boundary 11 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 11 250) :
    verifyTree (termNode 11) 144 (termRoot 11) = true :=
  Block.from_root (v := data0_0) (boundary 11 domain) domain
    (by decide +kernel) holds0_0 h
