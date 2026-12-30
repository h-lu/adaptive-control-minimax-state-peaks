module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face19.Data

/-! Terminal root 19. The kernel checks every transition on 110,738 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face19
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 19 := .inr (by decide)

theorem holds41_0 : Block.ok 19 data41_0 :=
  Block.pass (b := Block.empty) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds40_0 : Block.ok 19 data40_0 :=
  Block.pass (b := data41_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds41_0

theorem holds39_0 : Block.ok 19 data39_0 :=
  Block.pass (b := data40_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds40_0

theorem holds38_0 : Block.ok 19 data38_0 :=
  Block.pass (b := data39_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds39_0

theorem holds37_0 : Block.ok 19 data37_0 :=
  Block.pass (b := data38_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds38_0

theorem holds36_0 : Block.ok 19 data36_0 :=
  Block.pass (b := data37_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds37_0

theorem holds35_0 : Block.ok 19 data35_0 :=
  Block.pass (b := data36_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds36_0

theorem holds34_0 : Block.ok 19 data34_0 :=
  Block.pass (b := data35_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds35_0

theorem holds33_0 : Block.ok 19 data33_0 :=
  Block.pass (b := data34_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 19 data32_0 :=
  Block.pass (b := data33_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 19 data31_0 :=
  Block.pass (b := data32_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 19 data30_0 :=
  Block.pass (b := data31_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_1 : Block.ok 19 data29_1 :=
  Block.pass (b := (Block.part data30_0 1637 1603)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1637 1603 (by decide +kernel))

theorem holds29_0 : Block.ok 19 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1637)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1637 (by decide +kernel))

theorem holds28_1 : Block.ok 19 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2295 22) data29_1)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2295 22 (by decide +kernel)) holds29_1)

theorem holds28_0 : Block.ok 19 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2295)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2295 (by decide +kernel))

theorem holds27_1 : Block.ok 19 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 2812 182) data28_1)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2812 182 (by decide +kernel)) holds28_1)

theorem holds27_0 : Block.ok 19 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2812)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2812 (by decide +kernel))

theorem holds26_1 : Block.ok 19 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3336 68) data27_1)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3336 68 (by decide +kernel)) holds27_1)

theorem holds26_0 : Block.ok 19 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3336)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3336 (by decide +kernel))

theorem holds25_1 : Block.ok 19 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 3480 81) data26_1)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3480 81 (by decide +kernel)) holds26_1)

theorem holds25_0 : Block.ok 19 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 3480)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 3480 (by decide +kernel))

theorem holds24_2 : Block.ok 19 data24_2 :=
  Block.pass (b := (Block.part data25_1 970 2574)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 970 2574 (by decide +kernel))

theorem holds24_1 : Block.ok 19 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2097 1447) (Block.part data25_1 0 970))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2097 1447 (by decide +kernel)) (Block.ok.part holds25_1 0 970 (by decide +kernel)))

theorem holds24_0 : Block.ok 19 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2097)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2097 (by decide +kernel))

theorem holds23_2 : Block.ok 19 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 2264 180) data24_2)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2264 180 (by decide +kernel)) holds24_2)

theorem holds23_1 : Block.ok 19 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2213 230) (Block.part data24_1 0 2264))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2213 230 (by decide +kernel)) (Block.ok.part holds24_1 0 2264 (by decide +kernel)))

theorem holds23_0 : Block.ok 19 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2213)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2213 (by decide +kernel))

theorem holds22_2 : Block.ok 19 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2763 29) data23_2)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2763 29 (by decide +kernel)) holds23_2)

theorem holds22_1 : Block.ok 19 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2683 108) (Block.part data23_1 0 2763))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2683 108 (by decide +kernel)) (Block.ok.part holds23_1 0 2763 (by decide +kernel)))

theorem holds22_0 : Block.ok 19 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2683)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2683 (by decide +kernel))

theorem holds21_2 : Block.ok 19 data21_2 :=
  Block.pass (b := (Block.part data22_2 102 3228)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 102 3228 (by decide +kernel))

theorem holds21_1 : Block.ok 19 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 55 3275) (Block.part data22_2 0 102))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 55 3275 (by decide +kernel)) (Block.ok.part holds22_2 0 102 (by decide +kernel)))

theorem holds21_0 : Block.ok 19 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 55))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 55 (by decide +kernel)))

theorem holds20_2 : Block.ok 19 data20_2 :=
  Block.pass (b := (Block.part data21_2 55 3288)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 55 3288 (by decide +kernel))

theorem holds20_1 : Block.ok 19 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 43 3300) (Block.part data21_2 0 55))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 43 3300 (by decide +kernel)) (Block.ok.part holds21_2 0 55 (by decide +kernel)))

theorem holds20_0 : Block.ok 19 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 43))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 43 (by decide +kernel)))

theorem holds19_1 : Block.ok 19 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1464 1403) data20_2)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1464 1403 (by decide +kernel)) holds20_2)

theorem holds19_0 : Block.ok 19 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1464))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1464 (by decide +kernel)))

theorem holds18_1 : Block.ok 19 data18_1 :=
  Block.pass (b := (Block.part data19_1 92 3417)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 92 3417 (by decide +kernel))

theorem holds18_0 : Block.ok 19 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 92))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 92 (by decide +kernel)))

theorem holds17_1 : Block.ok 19 data17_1 :=
  Block.pass (b := (Block.part data18_1 56 2671)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_1 56 2671 (by decide +kernel))

theorem holds17_0 : Block.ok 19 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 56))) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 56 (by decide +kernel)))

theorem holds16_0 : Block.ok 19 data16_0 :=
  Block.pass (b := (Block.add data17_0 data17_1)) (boundary 19 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 holds17_1)

theorem holds15_0 : Block.ok 19 data15_0 :=
  Block.pass (b := data16_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 19 data14_0 :=
  Block.pass (b := data15_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 19 data13_0 :=
  Block.pass (b := data14_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 19 data12_0 :=
  Block.pass (b := data13_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 19 data11_0 :=
  Block.pass (b := data12_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 19 data10_0 :=
  Block.pass (b := data11_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 19 data9_0 :=
  Block.pass (b := data10_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 19 data8_0 :=
  Block.pass (b := data9_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 19 data7_0 :=
  Block.pass (b := data8_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 19 data6_0 :=
  Block.pass (b := data7_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 19 data5_0 :=
  Block.pass (b := data6_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 19 data4_0 :=
  Block.pass (b := data5_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 19 data3_0 :=
  Block.pass (b := data4_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 19 data2_0 :=
  Block.pass (b := data3_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 19 data1_0 :=
  Block.pass (b := data2_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 19 data0_0 :=
  Block.pass (b := data1_0) (boundary 19 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 19 250) :
    verifyTree (termNode 19) 144 (termRoot 19) = true :=
  Block.from_root (v := data0_0) (boundary 19 domain) domain
    (by decide +kernel) holds0_0 h
