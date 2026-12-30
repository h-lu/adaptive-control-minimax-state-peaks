module

public import PeakReview.Proofs.Edge20S008.Part00062

/-! Terminal root 20. The kernel checks every transition on 161,232 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 654 3238) (Block.part data13_2 0 1573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 654 3238 (by decide +kernel)) (Block.ok.part holds13_2 0 1573 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 654 (by decide +kernel)))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_16 3710 257) data12_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3710 257 (by decide +kernel)) holds12_17)

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_15 3383 584) (Block.part data12_16 0 3710))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3383 584 (by decide +kernel)) (Block.ok.part holds12_16 0 3710 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 3052 915) (Block.part data12_15 0 3383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3052 915 (by decide +kernel)) (Block.ok.part holds12_15 0 3383 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 2780 1186) (Block.part data12_14 0 3052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2780 1186 (by decide +kernel)) (Block.ok.part holds12_14 0 3052 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 2574 1393) (Block.part data12_13 0 2780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2574 1393 (by decide +kernel)) (Block.ok.part holds12_13 0 2780 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 2336 1631) (Block.part data12_12 0 2574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2336 1631 (by decide +kernel)) (Block.ok.part holds12_12 0 2574 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 2220 1747) (Block.part data12_11 0 2336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2220 1747 (by decide +kernel)) (Block.ok.part holds12_11 0 2336 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 2027 1939) (Block.part data12_10 0 2220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2027 1939 (by decide +kernel)) (Block.ok.part holds12_10 0 2220 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1751 2216) (Block.part data12_9 0 2027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1751 2216 (by decide +kernel)) (Block.ok.part holds12_9 0 2027 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1505 2462) (Block.part data12_8 0 1751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1505 2462 (by decide +kernel)) (Block.ok.part holds12_8 0 1751 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1339 2628) (Block.part data12_7 0 1505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1339 2628 (by decide +kernel)) (Block.ok.part holds12_7 0 1505 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1267 2700) (Block.part data12_6 0 1339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1267 2700 (by decide +kernel)) (Block.ok.part holds12_6 0 1339 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 946 3020) (Block.part data12_5 0 1267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 946 3020 (by decide +kernel)) (Block.ok.part holds12_5 0 1267 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 683 3284) (Block.part data12_4 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 683 3284 (by decide +kernel)) (Block.ok.part holds12_4 0 946 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 394 3573) (Block.part data12_3 0 683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 394 3573 (by decide +kernel)) (Block.ok.part holds12_3 0 683 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 183 3784) (Block.part data12_2 0 394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 183 3784 (by decide +kernel)) (Block.ok.part holds12_2 0 394 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 183))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 183 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_16 332 3495)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_16 332 3495 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_15 509 3317) (Block.part data11_16 0 332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 509 3317 (by decide +kernel)) (Block.ok.part holds11_16 0 332 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_14 578 3249) (Block.part data11_15 0 509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 578 3249 (by decide +kernel)) (Block.ok.part holds11_15 0 509 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_13 568 3258) (Block.part data11_14 0 578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 568 3258 (by decide +kernel)) (Block.ok.part holds11_14 0 578 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_12 486 3341) (Block.part data11_13 0 568))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 486 3341 (by decide +kernel)) (Block.ok.part holds11_13 0 568 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 381 3445) (Block.part data11_12 0 486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 381 3445 (by decide +kernel)) (Block.ok.part holds11_12 0 486 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 241 3586) (Block.part data11_11 0 381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 241 3586 (by decide +kernel)) (Block.ok.part holds11_11 0 381 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 182 3644) (Block.part data11_10 0 241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 182 3644 (by decide +kernel)) (Block.ok.part holds11_10 0 241 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 131 3696) (Block.part data11_9 0 182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 131 3696 (by decide +kernel)) (Block.ok.part holds11_9 0 182 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 43 3783) (Block.part data11_8 0 131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 43 3783 (by decide +kernel)) (Block.ok.part holds11_8 0 131 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3801 25) (Block.add data11_6 (Block.part data11_7 0 43)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3801 25 (by decide +kernel)) (Block.ok.add holds11_6 (Block.ok.part holds11_7 0 43 (by decide +kernel))))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3785 42) (Block.part data11_5 0 3801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3785 42 (by decide +kernel)) (Block.ok.part holds11_5 0 3801 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3780 46) (Block.part data11_4 0 3785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3780 46 (by decide +kernel)) (Block.ok.part holds11_4 0 3785 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3698 129) (Block.part data11_3 0 3780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3698 129 (by decide +kernel)) (Block.ok.part holds11_3 0 3780 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3675 151) (Block.part data11_2 0 3698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3675 151 (by decide +kernel)) (Block.ok.part holds11_2 0 3698 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3693 133) (Block.part data11_1 0 3675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3693 133 (by decide +kernel)) (Block.ok.part holds11_1 0 3675 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3693)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3693 (by decide +kernel))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_15 3368 430) data10_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3368 430 (by decide +kernel)) holds10_16)

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_14 2782 1015) (Block.part data10_15 0 3368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2782 1015 (by decide +kernel)) (Block.ok.part holds10_15 0 3368 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 2278 1520) (Block.part data10_14 0 2782))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2278 1520 (by decide +kernel)) (Block.ok.part holds10_14 0 2782 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 1688 2109) (Block.part data10_13 0 2278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1688 2109 (by decide +kernel)) (Block.ok.part holds10_13 0 2278 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 1192 2606) (Block.part data10_12 0 1688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1192 2606 (by decide +kernel)) (Block.ok.part holds10_12 0 1688 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 635 3163) (Block.part data10_11 0 1192))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 635 3163 (by decide +kernel)) (Block.ok.part holds10_11 0 1192 (by decide +kernel)))
