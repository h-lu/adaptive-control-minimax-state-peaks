module

public import PeakReview.Proofs.Face13.Part00006

/-! Terminal root 13. The kernel checks every transition on 120,558 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face13
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_1 : Block.ok 13 data23_1 :=
  Block.pass (b := (Block.part data24_1 61 2852)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 61 2852 (by decide +kernel))

theorem holds23_0 : Block.ok 13 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 61))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 61 (by decide +kernel)))

theorem holds22_5 : Block.ok 13 data22_5 :=
  Block.pass (b := (Block.part data23_4 783 2665)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 783 2665 (by decide +kernel))

theorem holds22_4 : Block.ok 13 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1423 2025) (Block.part data23_4 0 783))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1423 2025 (by decide +kernel)) (Block.ok.part holds23_4 0 783 (by decide +kernel)))

theorem holds22_3 : Block.ok 13 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1991 1457) (Block.part data23_3 0 1423))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1991 1457 (by decide +kernel)) (Block.ok.part holds23_3 0 1423 (by decide +kernel)))

theorem holds22_2 : Block.ok 13 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2507 941) (Block.part data23_2 0 1991))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2507 941 (by decide +kernel)) (Block.ok.part holds23_2 0 1991 (by decide +kernel)))

theorem holds22_1 : Block.ok 13 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3032 416) (Block.part data23_1 0 2507))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3032 416 (by decide +kernel)) (Block.ok.part holds23_1 0 2507 (by decide +kernel)))

theorem holds22_0 : Block.ok 13 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3032)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3032 (by decide +kernel))

theorem holds21_5 : Block.ok 13 data21_5 :=
  Block.pass (b := (Block.part data22_5 30 3398)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 30 3398 (by decide +kernel))

theorem holds21_4 : Block.ok 13 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3318 110) (Block.add data22_4 (Block.part data22_5 0 30)))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3318 110 (by decide +kernel)) (Block.ok.add holds22_4 (Block.ok.part holds22_5 0 30 (by decide +kernel))))

theorem holds21_3 : Block.ok 13 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3406 22) (Block.part data22_3 0 3318))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3406 22 (by decide +kernel)) (Block.ok.part holds22_3 0 3318 (by decide +kernel)))

theorem holds21_2 : Block.ok 13 data21_2 :=
  Block.pass (b := (Block.part data22_2 120 3286)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 120 3286 (by decide +kernel))

theorem holds21_1 : Block.ok 13 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 72 3356) (Block.part data22_2 0 120))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 72 3356 (by decide +kernel)) (Block.ok.part holds22_2 0 120 (by decide +kernel)))

theorem holds21_0 : Block.ok 13 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 72))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 72 (by decide +kernel)))

theorem holds20_5 : Block.ok 13 data20_5 :=
  Block.pass (b := (Block.part data21_5 157 3351)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 157 3351 (by decide +kernel))

theorem holds20_4 : Block.ok 13 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 274 3233) (Block.part data21_5 0 157))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 274 3233 (by decide +kernel)) (Block.ok.part holds21_5 0 157 (by decide +kernel)))

theorem holds20_3 : Block.ok 13 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 344 3163) (Block.part data21_4 0 274))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 344 3163 (by decide +kernel)) (Block.ok.part holds21_4 0 274 (by decide +kernel)))

theorem holds20_2 : Block.ok 13 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 291 3217) (Block.part data21_3 0 344))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 291 3217 (by decide +kernel)) (Block.ok.part holds21_3 0 344 (by decide +kernel)))

theorem holds20_1 : Block.ok 13 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 73 3434) (Block.part data21_2 0 291))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 73 3434 (by decide +kernel)) (Block.ok.part holds21_2 0 291 (by decide +kernel)))

theorem holds20_0 : Block.ok 13 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 73))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 73 (by decide +kernel)))

theorem holds19_4 : Block.ok 13 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 2645 551) data20_5)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2645 551 (by decide +kernel)) holds20_5)

theorem holds19_3 : Block.ok 13 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2022 1174) (Block.part data20_4 0 2645))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2022 1174 (by decide +kernel)) (Block.ok.part holds20_4 0 2645 (by decide +kernel)))

theorem holds19_2 : Block.ok 13 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1407 1789) (Block.part data20_3 0 2022))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1407 1789 (by decide +kernel)) (Block.ok.part holds20_3 0 2022 (by decide +kernel)))

theorem holds19_1 : Block.ok 13 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 691 2505) (Block.part data20_2 0 1407))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 691 2505 (by decide +kernel)) (Block.ok.part holds20_2 0 1407 (by decide +kernel)))

theorem holds19_0 : Block.ok 13 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 691))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 691 (by decide +kernel)))

theorem holds18_2 : Block.ok 13 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_3 1082 1939) data19_4)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1082 1939 (by decide +kernel)) holds19_4)

theorem holds18_1 : Block.ok 13 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 2137 884) (Block.add data19_2 (Block.part data19_3 0 1082)))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2137 884 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 1082 (by decide +kernel))))

theorem holds18_0 : Block.ok 13 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 2137))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 2137 (by decide +kernel)))

theorem holds17_1 : Block.ok 13 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1772 1677) data18_2)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1772 1677 (by decide +kernel)) holds18_2)

theorem holds17_0 : Block.ok 13 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1772))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1772 (by decide +kernel)))

theorem holds16_1 : Block.ok 13 data16_1 :=
  Block.pass (b := (Block.part data17_1 40 3463)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_1 40 3463 (by decide +kernel))

theorem holds16_0 : Block.ok 13 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 40))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 40 (by decide +kernel)))

theorem holds15_1 : Block.ok 13 data15_1 :=
  Block.pass (b := (Block.part data16_1 17 2311)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 17 2311 (by decide +kernel))

theorem holds15_0 : Block.ok 13 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 17))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 17 (by decide +kernel)))

theorem holds14_1 : Block.ok 13 data14_1 :=
  Block.pass (b := (Block.part data15_1 57 2242)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 57 2242 (by decide +kernel))

theorem holds14_0 : Block.ok 13 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 57))) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 57 (by decide +kernel)))

theorem holds13_0 : Block.ok 13 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (boundary 13 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 13 data12_0 :=
  Block.pass (b := data13_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 13 data11_0 :=
  Block.pass (b := data12_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 13 data10_0 :=
  Block.pass (b := data11_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 13 data9_0 :=
  Block.pass (b := data10_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 13 data8_0 :=
  Block.pass (b := data9_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 13 data7_0 :=
  Block.pass (b := data8_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 13 data6_0 :=
  Block.pass (b := data7_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 13 data5_0 :=
  Block.pass (b := data6_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 13 data4_0 :=
  Block.pass (b := data5_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 13 data3_0 :=
  Block.pass (b := data4_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 13 data2_0 :=
  Block.pass (b := data3_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 13 data1_0 :=
  Block.pass (b := data2_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 13 data0_0 :=
  Block.pass (b := data1_0) (boundary 13 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 13 250) :
    verifyTree (termNode 13) 144 (termRoot 13) = true :=
  Block.from_root (v := data0_0) (boundary 13 domain) domain
    (by decide +kernel) holds0_0 h
