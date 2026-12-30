module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face23.Data

/-! Terminal root 23. The kernel checks every transition on 78,860 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face23
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 23 := .inr (by decide)

theorem holds36_0 : Block.ok 23 data36_0 :=
  Block.pass (b := Block.empty) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds35_0 : Block.ok 23 data35_0 :=
  Block.pass (b := data36_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds36_0

theorem holds34_0 : Block.ok 23 data34_0 :=
  Block.pass (b := data35_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds35_0

theorem holds33_0 : Block.ok 23 data33_0 :=
  Block.pass (b := data34_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 23 data32_0 :=
  Block.pass (b := data33_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 23 data31_0 :=
  Block.pass (b := data32_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 23 data30_0 :=
  Block.pass (b := data31_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 23 data29_0 :=
  Block.pass (b := data30_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 23 data28_0 :=
  Block.pass (b := data29_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 23 data27_0 :=
  Block.pass (b := data28_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 23 data26_0 :=
  Block.pass (b := data27_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_1 : Block.ok 23 data25_1 :=
  Block.pass (b := (Block.part data26_0 1677 1749)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1677 1749 (by decide +kernel))

theorem holds25_0 : Block.ok 23 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1677)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1677 (by decide +kernel))

theorem holds24_1 : Block.ok 23 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1884 133) data25_1)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1884 133 (by decide +kernel)) holds25_1)

theorem holds24_0 : Block.ok 23 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1884)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1884 (by decide +kernel))

theorem holds23_1 : Block.ok 23 data23_1 :=
  Block.pass (b := (Block.part data24_1 9 2323)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 9 2323 (by decide +kernel))

theorem holds23_0 : Block.ok 23 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 9))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 9 (by decide +kernel)))

theorem holds22_2 : Block.ok 23 data22_2 :=
  Block.pass (b := (Block.part data23_1 847 2033)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 847 2033 (by decide +kernel))

theorem holds22_1 : Block.ok 23 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1787 1092) (Block.part data23_1 0 847))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1787 1092 (by decide +kernel)) (Block.ok.part holds23_1 0 847 (by decide +kernel)))

theorem holds22_0 : Block.ok 23 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1787)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1787 (by decide +kernel))

theorem holds21_2 : Block.ok 23 data21_2 :=
  Block.pass (b := (Block.part data22_2 33 2634)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 33 2634 (by decide +kernel))

theorem holds21_1 : Block.ok 23 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 45 2621) (Block.part data22_2 0 33))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 45 2621 (by decide +kernel)) (Block.ok.part holds22_2 0 33 (by decide +kernel)))

theorem holds21_0 : Block.ok 23 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 45))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 45 (by decide +kernel)))

theorem holds20_2 : Block.ok 23 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3094 19) data21_2)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3094 19 (by decide +kernel)) holds21_2)

theorem holds20_1 : Block.ok 23 data20_1 :=
  Block.pass (b := (Block.part data21_1 36 3058)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 36 3058 (by decide +kernel))

theorem holds20_0 : Block.ok 23 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 36))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 36 (by decide +kernel)))

theorem holds19_2 : Block.ok 23 data19_2 :=
  Block.pass (b := (Block.part data20_2 104 2905)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 104 2905 (by decide +kernel))

theorem holds19_1 : Block.ok 23 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 90 2919) (Block.part data20_2 0 104))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 90 2919 (by decide +kernel)) (Block.ok.part holds20_2 0 104 (by decide +kernel)))

theorem holds19_0 : Block.ok 23 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 90))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 90 (by decide +kernel)))

theorem holds18_1 : Block.ok 23 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1385 1159) data19_2)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1385 1159 (by decide +kernel)) holds19_2)

theorem holds18_0 : Block.ok 23 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1385))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1385 (by decide +kernel)))

theorem holds17_1 : Block.ok 23 data17_1 :=
  Block.pass (b := (Block.part data18_1 47 2845)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_1 47 2845 (by decide +kernel))

theorem holds17_0 : Block.ok 23 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 47))) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 47 (by decide +kernel)))

theorem holds16_0 : Block.ok 23 data16_0 :=
  Block.pass (b := (Block.add data17_0 data17_1)) (boundary 23 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 holds17_1)

theorem holds15_0 : Block.ok 23 data15_0 :=
  Block.pass (b := data16_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 23 data14_0 :=
  Block.pass (b := data15_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 23 data13_0 :=
  Block.pass (b := data14_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 23 data12_0 :=
  Block.pass (b := data13_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 23 data11_0 :=
  Block.pass (b := data12_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 23 data10_0 :=
  Block.pass (b := data11_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 23 data9_0 :=
  Block.pass (b := data10_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 23 data8_0 :=
  Block.pass (b := data9_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 23 data7_0 :=
  Block.pass (b := data8_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 23 data6_0 :=
  Block.pass (b := data7_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 23 data5_0 :=
  Block.pass (b := data6_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 23 data4_0 :=
  Block.pass (b := data5_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 23 data3_0 :=
  Block.pass (b := data4_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 23 data2_0 :=
  Block.pass (b := data3_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 23 data1_0 :=
  Block.pass (b := data2_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 23 data0_0 :=
  Block.pass (b := data1_0) (boundary 23 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 23 250) :
    verifyTree (termNode 23) 144 (termRoot 23) = true :=
  Block.from_root (v := data0_0) (boundary 23 domain) domain
    (by decide +kernel) holds0_0 h
