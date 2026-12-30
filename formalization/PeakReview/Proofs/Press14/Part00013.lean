module

public import PeakReview.Proofs.Press14.Part00006

/-! Terminal root 14. The kernel checks every transition on 128,609 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press14
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_2 : Block.ok 14 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_2 508 3296) (Block.part data30_3 0 552))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 508 3296 (by decide +kernel)) (Block.ok.part holds30_3 0 552 (by decide +kernel)))

theorem holds29_1 : Block.ok 14 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_1 360 3444) (Block.part data30_2 0 508))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 360 3444 (by decide +kernel)) (Block.ok.part holds30_2 0 508 (by decide +kernel)))

theorem holds29_0 : Block.ok 14 data29_0 :=
  Block.pass (b := (Block.add data30_0 (Block.part data30_1 0 360))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds30_0 (Block.ok.part holds30_1 0 360 (by decide +kernel)))

theorem holds28_5 : Block.ok 14 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_5 3346 407) data29_6)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 3346 407 (by decide +kernel)) holds29_6)

theorem holds28_4 : Block.ok 14 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_4 2755 997) (Block.part data29_5 0 3346))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 2755 997 (by decide +kernel)) (Block.ok.part holds29_5 0 3346 (by decide +kernel)))

theorem holds28_3 : Block.ok 14 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_3 2095 1658) (Block.part data29_4 0 2755))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2095 1658 (by decide +kernel)) (Block.ok.part holds29_4 0 2755 (by decide +kernel)))

theorem holds28_2 : Block.ok 14 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_2 1649 2103) (Block.part data29_3 0 2095))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1649 2103 (by decide +kernel)) (Block.ok.part holds29_3 0 2095 (by decide +kernel)))

theorem holds28_1 : Block.ok 14 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_1 907 2846) (Block.part data29_2 0 1649))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 907 2846 (by decide +kernel)) (Block.ok.part holds29_2 0 1649 (by decide +kernel)))

theorem holds28_0 : Block.ok 14 data28_0 :=
  Block.pass (b := (Block.add data29_0 (Block.part data29_1 0 907))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds29_0 (Block.ok.part holds29_1 0 907 (by decide +kernel)))

theorem holds27_5 : Block.ok 14 data27_5 :=
  Block.pass (b := (Block.part data28_5 69 3946)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_5 69 3946 (by decide +kernel))

theorem holds27_4 : Block.ok 14 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 84 3931) (Block.part data28_5 0 69))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 84 3931 (by decide +kernel)) (Block.ok.part holds28_5 0 69 (by decide +kernel)))

theorem holds27_3 : Block.ok 14 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 65 3950) (Block.part data28_4 0 84))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 65 3950 (by decide +kernel)) (Block.ok.part holds28_4 0 84 (by decide +kernel)))

theorem holds27_2 : Block.ok 14 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 92 3923) (Block.part data28_3 0 65))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 92 3923 (by decide +kernel)) (Block.ok.part holds28_3 0 65 (by decide +kernel)))

theorem holds27_1 : Block.ok 14 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 29 3986) (Block.part data28_2 0 92))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 29 3986 (by decide +kernel)) (Block.ok.part holds28_2 0 92 (by decide +kernel)))

theorem holds27_0 : Block.ok 14 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 29))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 29 (by decide +kernel)))

theorem holds26_3 : Block.ok 14 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_4 1797 1628) data27_5)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 1797 1628 (by decide +kernel)) holds27_5)

theorem holds26_2 : Block.ok 14 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_3 60 3364) (Block.part data27_4 0 1797))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 60 3364 (by decide +kernel)) (Block.ok.part holds27_4 0 1797 (by decide +kernel)))

theorem holds26_1 : Block.ok 14 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 1801 1624) (Block.add data27_2 (Block.part data27_3 0 60)))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1801 1624 (by decide +kernel)) (Block.ok.add holds27_2 (Block.ok.part holds27_3 0 60 (by decide +kernel))))

theorem holds26_0 : Block.ok 14 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 1801))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 1801 (by decide +kernel)))

theorem holds25_2 : Block.ok 14 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2744 1219) data26_3)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2744 1219 (by decide +kernel)) holds26_3)

theorem holds25_1 : Block.ok 14 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1488 2475) (Block.part data26_2 0 2744))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1488 2475 (by decide +kernel)) (Block.ok.part holds26_2 0 2744 (by decide +kernel)))

theorem holds25_0 : Block.ok 14 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1488))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1488 (by decide +kernel)))

theorem holds24_2 : Block.ok 14 data24_2 :=
  Block.pass (b := (Block.part data25_2 73 3896)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_2 73 3896 (by decide +kernel))

theorem holds24_1 : Block.ok 14 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 47 3922) (Block.part data25_2 0 73))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 47 3922 (by decide +kernel)) (Block.ok.part holds25_2 0 73 (by decide +kernel)))

theorem holds24_0 : Block.ok 14 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 47))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 47 (by decide +kernel)))

theorem holds23_2 : Block.ok 14 data23_2 :=
  Block.pass (b := (Block.part data24_2 35 3200)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 35 3200 (by decide +kernel))

theorem holds23_1 : Block.ok 14 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 58 3176) (Block.part data24_2 0 35))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 58 3176 (by decide +kernel)) (Block.ok.part holds24_2 0 35 (by decide +kernel)))

theorem holds23_0 : Block.ok 14 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 58))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 58 (by decide +kernel)))

theorem holds22_1 : Block.ok 14 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 1427 1458) data23_2)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1427 1458 (by decide +kernel)) holds23_2)

theorem holds22_0 : Block.ok 14 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 1427))) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 1427 (by decide +kernel)))

theorem holds21_1 : Block.ok 14 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3786 20) data22_1)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3786 20 (by decide +kernel)) holds22_1)

theorem holds21_0 : Block.ok 14 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3786)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3786 (by decide +kernel))

theorem holds20_1 : Block.ok 14 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2979 32) data21_1)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2979 32 (by decide +kernel)) holds21_1)

theorem holds20_0 : Block.ok 14 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2979)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2979 (by decide +kernel))

theorem holds19_0 : Block.ok 14 data19_0 :=
  Block.pass (b := (Block.add data20_0 data20_1)) (pressureRule 14 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 holds20_1)

theorem holds18_0 : Block.ok 14 data18_0 :=
  Block.pass (b := data19_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds19_0

theorem holds17_0 : Block.ok 14 data17_0 :=
  Block.pass (b := data18_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds18_0

theorem holds16_0 : Block.ok 14 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 14 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 14 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 14 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 14 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 14 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 14 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 14 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 14 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 14 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 14 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 14 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 14 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 14 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 14 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 14 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 14 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 14 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 14 250) :
    verifyTree (termNode 14) 144 (termRoot 14) = true :=
  Block.from_root (v := data0_0) (pressureRule 14 domain) domain
    (by decide +kernel) holds0_0 h
