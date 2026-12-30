module

public import PeakReview.Proofs.Press12.Part00243

/-! Terminal root 12. The kernel checks every transition on 57,977 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_5 : Block.ok 12 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_6 2795 1102) data23_7)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2795 1102 (by decide +kernel)) holds23_7)

theorem holds22_4 : Block.ok 12 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_5 1440 2458) (Block.part data23_6 0 2795))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1440 2458 (by decide +kernel)) (Block.ok.part holds23_6 0 2795 (by decide +kernel)))

theorem holds22_3 : Block.ok 12 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_4 237 3660) (Block.part data23_5 0 1440))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 237 3660 (by decide +kernel)) (Block.ok.part holds23_5 0 1440 (by decide +kernel)))

theorem holds22_2 : Block.ok 12 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 2790 1108) (Block.add data23_3 (Block.part data23_4 0 237)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2790 1108 (by decide +kernel)) (Block.ok.add holds23_3 (Block.ok.part holds23_4 0 237 (by decide +kernel))))

theorem holds22_1 : Block.ok 12 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 1510 2387) (Block.part data23_2 0 2790))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1510 2387 (by decide +kernel)) (Block.ok.part holds23_2 0 2790 (by decide +kernel)))

theorem holds22_0 : Block.ok 12 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 1510))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 1510 (by decide +kernel)))

theorem holds21_3 : Block.ok 12 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_4 1837 1703) data22_5)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1837 1703 (by decide +kernel)) holds22_5)

theorem holds21_2 : Block.ok 12 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_3 125 3415) (Block.part data22_4 0 1837))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 125 3415 (by decide +kernel)) (Block.ok.part holds22_4 0 1837 (by decide +kernel)))

theorem holds21_1 : Block.ok 12 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 1844 1696) (Block.add data22_2 (Block.part data22_3 0 125)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1844 1696 (by decide +kernel)) (Block.ok.add holds22_2 (Block.ok.part holds22_3 0 125 (by decide +kernel))))

theorem holds21_0 : Block.ok 12 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 1844))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 1844 (by decide +kernel)))

theorem holds20_2 : Block.ok 12 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 2260 1236) data21_3)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2260 1236 (by decide +kernel)) holds21_3)

theorem holds20_1 : Block.ok 12 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 1159 2337) (Block.part data21_2 0 2260))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1159 2337 (by decide +kernel)) (Block.ok.part holds21_2 0 2260 (by decide +kernel)))

theorem holds20_0 : Block.ok 12 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 1159))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 1159 (by decide +kernel)))

theorem holds19_1 : Block.ok 12 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1503 1694) data20_2)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1503 1694 (by decide +kernel)) holds20_2)

theorem holds19_0 : Block.ok 12 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1503))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1503 (by decide +kernel)))

theorem holds18_0 : Block.ok 12 data18_0 :=
  Block.pass (b := (Block.add data19_0 data19_1)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 holds19_1)

theorem holds17_0 : Block.ok 12 data17_0 :=
  Block.pass (b := data18_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds18_0

theorem holds16_0 : Block.ok 12 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 12 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 12 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 12 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 12 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 12 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 12 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 12 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 12 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 12 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 12 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 12 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 12 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 12 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 12 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 12 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 12 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 12 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 12 250) :
    verifyTree (termNode 12) 144 (termRoot 12) = true :=
  Block.from_root (v := data0_0) (pressureRule 12 domain) domain
    (by decide +kernel) holds0_0 h
