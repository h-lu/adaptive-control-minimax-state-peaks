module

public import PeakReview.Proofs.Edge16S026.Part00090

/-! Terminal root 16. The kernel checks every transition on 154,751 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2964 946) (Block.part data13_4 0 3843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2964 946 (by decide +kernel)) (Block.ok.part holds13_4 0 3843 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2076 1834) (Block.part data13_3 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2076 1834 (by decide +kernel)) (Block.ok.part holds13_3 0 2964 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1068 2842) (Block.part data13_2 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1068 2842 (by decide +kernel)) (Block.ok.part holds13_2 0 2076 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1068 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_8 109 3759)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_8 109 3759 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 165 3703) (Block.part data12_8 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 165 3703 (by decide +kernel)) (Block.ok.part holds12_8 0 109 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 153 3714) (Block.part data12_7 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 153 3714 (by decide +kernel)) (Block.ok.part holds12_7 0 165 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 176 3692) (Block.part data12_6 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 176 3692 (by decide +kernel)) (Block.ok.part holds12_6 0 153 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 349 3518) (Block.part data12_5 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 349 3518 (by decide +kernel)) (Block.ok.part holds12_5 0 176 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 436 3432) (Block.part data12_4 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 436 3432 (by decide +kernel)) (Block.ok.part holds12_4 0 349 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 449 3418) (Block.part data12_3 0 436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 449 3418 (by decide +kernel)) (Block.ok.part holds12_3 0 436 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 349 3519) (Block.part data12_2 0 449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 349 3519 (by decide +kernel)) (Block.ok.part holds12_2 0 449 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 349 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 3482 125) data11_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3482 125 (by decide +kernel)) holds11_8)

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 3170 438) (Block.part data11_7 0 3482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3170 438 (by decide +kernel)) (Block.ok.part holds11_7 0 3482 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2884 723) (Block.part data11_6 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2884 723 (by decide +kernel)) (Block.ok.part holds11_6 0 3170 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 2510 1098) (Block.part data11_5 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2510 1098 (by decide +kernel)) (Block.ok.part holds11_5 0 2884 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 2053 1554) (Block.part data11_4 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2053 1554 (by decide +kernel)) (Block.ok.part holds11_4 0 2510 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1358 2250) (Block.part data11_3 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1358 2250 (by decide +kernel)) (Block.ok.part holds11_3 0 2053 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 675 2932) (Block.part data11_2 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 675 2932 (by decide +kernel)) (Block.ok.part holds11_2 0 1358 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 675 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 2604 1053) data10_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2604 1053 (by decide +kernel)) holds10_7)

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 1387 2271) (Block.part data10_6 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1387 2271 (by decide +kernel)) (Block.ok.part holds10_6 0 2604 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_4 158 3499) (Block.part data10_5 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 158 3499 (by decide +kernel)) (Block.ok.part holds10_5 0 1387 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2644 1013) (Block.add data10_3 (Block.part data10_4 0 158)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2644 1013 (by decide +kernel)) (Block.ok.add holds10_3 (Block.ok.part holds10_4 0 158 (by decide +kernel))))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1427 2231) (Block.part data10_2 0 2644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1427 2231 (by decide +kernel)) (Block.ok.part holds10_2 0 2644 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1427 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 3230 736) data9_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3230 736 (by decide +kernel)) holds9_5)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2354 1613) (Block.part data9_4 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2354 1613 (by decide +kernel)) (Block.ok.part holds9_4 0 3230 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1517 2449) (Block.part data9_3 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1517 2449 (by decide +kernel)) (Block.ok.part holds9_3 0 2354 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 768 3199) (Block.part data9_2 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 768 3199 (by decide +kernel)) (Block.ok.part holds9_2 0 1517 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 768 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_3 1237 2250) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1237 2250 (by decide +kernel)) holds8_4)

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 2367 1120) (Block.add data8_2 (Block.part data8_3 0 1237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2367 1120 (by decide +kernel)) (Block.ok.add holds8_2 (Block.ok.part holds8_3 0 1237 (by decide +kernel))))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 2367 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 2090 1911) data7_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2090 1911 (by decide +kernel)) holds7_2)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 2090 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_1 83 3785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 83 3785 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 83 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 data5_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 holds5_1)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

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
