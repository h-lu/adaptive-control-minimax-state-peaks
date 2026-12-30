module

public import PeakReview.Proofs.Face9.Part00013

/-! Terminal root 9. The kernel checks every transition on 81,085 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face9
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_5 : Block.ok 9 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 2653 851) (Block.part data21_6 0 3112))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2653 851 (by decide +kernel)) (Block.ok.part holds21_6 0 3112 (by decide +kernel)))

theorem holds20_4 : Block.ok 9 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 2182 1321) (Block.part data21_5 0 2653))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2182 1321 (by decide +kernel)) (Block.ok.part holds21_5 0 2653 (by decide +kernel)))

theorem holds20_3 : Block.ok 9 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 1695 1809) (Block.part data21_4 0 2182))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1695 1809 (by decide +kernel)) (Block.ok.part holds21_4 0 2182 (by decide +kernel)))

theorem holds20_2 : Block.ok 9 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1144 2359) (Block.part data21_3 0 1695))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1144 2359 (by decide +kernel)) (Block.ok.part holds21_3 0 1695 (by decide +kernel)))

theorem holds20_1 : Block.ok 9 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 563 2941) (Block.part data21_2 0 1144))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 563 2941 (by decide +kernel)) (Block.ok.part holds21_2 0 1144 (by decide +kernel)))

theorem holds20_0 : Block.ok 9 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 563))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 563 (by decide +kernel)))

theorem holds19_5 : Block.ok 9 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 3023 456) data20_6)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3023 456 (by decide +kernel)) holds20_6)

theorem holds19_4 : Block.ok 9 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 2351 1129) (Block.part data20_5 0 3023))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2351 1129 (by decide +kernel)) (Block.ok.part holds20_5 0 3023 (by decide +kernel)))

theorem holds19_3 : Block.ok 9 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1824 1655) (Block.part data20_4 0 2351))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1824 1655 (by decide +kernel)) (Block.ok.part holds20_4 0 2351 (by decide +kernel)))

theorem holds19_2 : Block.ok 9 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1159 2321) (Block.part data20_3 0 1824))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1159 2321 (by decide +kernel)) (Block.ok.part holds20_3 0 1824 (by decide +kernel)))

theorem holds19_1 : Block.ok 9 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 580 2899) (Block.part data20_2 0 1159))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 580 2899 (by decide +kernel)) (Block.ok.part holds20_2 0 1159 (by decide +kernel)))

theorem holds19_0 : Block.ok 9 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 580))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 580 (by decide +kernel)))

theorem holds18_3 : Block.ok 9 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 1622 1453) data19_5)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1622 1453 (by decide +kernel)) holds19_5)

theorem holds18_2 : Block.ok 9 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_3 115 2960) (Block.part data19_4 0 1622))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 115 2960 (by decide +kernel)) (Block.ok.part holds19_4 0 1622 (by decide +kernel)))

theorem holds18_1 : Block.ok 9 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1538 1537) (Block.add data19_2 (Block.part data19_3 0 115)))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1538 1537 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 115 (by decide +kernel))))

theorem holds18_0 : Block.ok 9 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1538))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1538 (by decide +kernel)))

theorem holds17_2 : Block.ok 9 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2175 967) data18_3)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2175 967 (by decide +kernel)) holds18_3)

theorem holds17_1 : Block.ok 9 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1083 2059) (Block.part data18_2 0 2175))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1083 2059 (by decide +kernel)) (Block.ok.part holds18_2 0 2175 (by decide +kernel)))

theorem holds17_0 : Block.ok 9 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1083))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1083 (by decide +kernel)))

theorem holds16_1 : Block.ok 9 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1350 1418) data17_2)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1350 1418 (by decide +kernel)) holds17_2)

theorem holds16_0 : Block.ok 9 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1350))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1350 (by decide +kernel)))

theorem holds15_1 : Block.ok 9 data15_1 :=
  Block.pass (b := (Block.part data16_1 66 2462)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 66 2462 (by decide +kernel))

theorem holds15_0 : Block.ok 9 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 66))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 66 (by decide +kernel)))

theorem holds14_1 : Block.ok 9 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 2305 104) data15_1)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 2305 104 (by decide +kernel)) holds15_1)

theorem holds14_0 : Block.ok 9 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 2305)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 2305 (by decide +kernel))

theorem holds13_0 : Block.ok 9 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 9 data12_0 :=
  Block.pass (b := data13_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 9 data11_0 :=
  Block.pass (b := data12_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 9 data10_0 :=
  Block.pass (b := data11_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 9 data9_0 :=
  Block.pass (b := data10_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 9 data8_0 :=
  Block.pass (b := data9_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 9 data7_0 :=
  Block.pass (b := data8_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 9 data6_0 :=
  Block.pass (b := data7_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 9 data5_0 :=
  Block.pass (b := data6_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 9 data4_0 :=
  Block.pass (b := data5_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 9 data3_0 :=
  Block.pass (b := data4_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 9 data2_0 :=
  Block.pass (b := data3_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 9 data1_0 :=
  Block.pass (b := data2_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 9 data0_0 :=
  Block.pass (b := data1_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 9 250) :
    verifyTree (termNode 9) 144 (termRoot 9) = true :=
  Block.from_root (v := data0_0) (boundary 9 domain) domain
    (by decide +kernel) holds0_0 h
