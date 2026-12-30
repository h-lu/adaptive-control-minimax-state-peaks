module

public import PeakReview.Proofs.Edge16S100.Part00013

/-! Terminal root 16. The kernel checks every transition on 156,955 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S100
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 3076 840) data16_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3076 840 (by decide +kernel)) holds16_10)

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 2218 1698) (Block.part data16_9 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2218 1698 (by decide +kernel)) (Block.ok.part holds16_9 0 3076 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 1361 2554) (Block.part data16_8 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1361 2554 (by decide +kernel)) (Block.ok.part holds16_8 0 2218 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 386 3530) (Block.part data16_7 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 386 3530 (by decide +kernel)) (Block.ok.part holds16_7 0 1361 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 3351 565) (Block.add data16_5 (Block.part data16_6 0 386)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3351 565 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 386 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2384 1531) (Block.part data16_4 0 3351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2384 1531 (by decide +kernel)) (Block.ok.part holds16_4 0 3351 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1594 2322) (Block.part data16_3 0 2384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1594 2322 (by decide +kernel)) (Block.ok.part holds16_3 0 2384 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 739 3177) (Block.part data16_2 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 739 3177 (by decide +kernel)) (Block.ok.part holds16_2 0 1594 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 739 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2945 818) data15_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2945 818 (by decide +kernel)) holds15_8)

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1941 1823) (Block.part data15_7 0 2945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1941 1823 (by decide +kernel)) (Block.ok.part holds15_7 0 2945 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 910 2853) (Block.part data15_6 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 910 2853 (by decide +kernel)) (Block.ok.part holds15_6 0 1941 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3456 307) (Block.add data15_4 (Block.part data15_5 0 910)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3456 307 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 910 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2202 1562) (Block.part data15_3 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2202 1562 (by decide +kernel)) (Block.ok.part holds15_3 0 3456 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1022 2741) (Block.part data15_2 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1022 2741 (by decide +kernel)) (Block.ok.part holds15_2 0 2202 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1022 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3246 617) data14_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3246 617 (by decide +kernel)) holds14_6)

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2653 1210) (Block.part data14_5 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2653 1210 (by decide +kernel)) (Block.ok.part holds14_5 0 3246 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1968 1896) (Block.part data14_4 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1968 1896 (by decide +kernel)) (Block.ok.part holds14_4 0 2653 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1158 2705) (Block.part data14_3 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1158 2705 (by decide +kernel)) (Block.ok.part holds14_3 0 1968 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 580 3283) (Block.part data14_2 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 580 3283 (by decide +kernel)) (Block.ok.part holds14_2 0 1158 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 580 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_4 3785 155) data13_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3785 155 (by decide +kernel)) holds13_5)

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_3 3713 228) (Block.part data13_4 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3713 228 (by decide +kernel)) (Block.ok.part holds13_4 0 3785 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_2 3562 378) (Block.part data13_3 0 3713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3562 378 (by decide +kernel)) (Block.ok.part holds13_3 0 3713 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 3511 430) (Block.part data13_2 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3511 430 (by decide +kernel)) (Block.ok.part holds13_2 0 3562 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 3580 360) (Block.part data13_1 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3580 360 (by decide +kernel)) (Block.ok.part holds13_1 0 3511 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 3580)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 3580 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_5 319 3546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 319 3546 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_4 603 3261) (Block.part data12_5 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 603 3261 (by decide +kernel)) (Block.ok.part holds12_5 0 319 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 1033 2831) (Block.part data12_4 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1033 2831 (by decide +kernel)) (Block.ok.part holds12_4 0 603 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 1435 2429) (Block.part data12_3 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1435 2429 (by decide +kernel)) (Block.ok.part holds12_3 0 1033 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 2028 1836) (Block.part data12_2 0 1435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2028 1836 (by decide +kernel)) (Block.ok.part holds12_2 0 1435 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2889 975) (Block.part data12_1 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2889 975 (by decide +kernel)) (Block.ok.part holds12_1 0 2028 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2889 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3435 119) data11_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3435 119 (by decide +kernel)) holds11_6)

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3385 168) (Block.part data11_5 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3385 168 (by decide +kernel)) (Block.ok.part holds11_5 0 3435 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3488 66) (Block.part data11_4 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3488 66 (by decide +kernel)) (Block.ok.part holds11_4 0 3385 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3458 95) (Block.part data11_3 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3458 95 (by decide +kernel)) (Block.ok.part holds11_3 0 3488 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3450 104) (Block.part data11_2 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3450 104 (by decide +kernel)) (Block.ok.part holds11_2 0 3458 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3458 95) (Block.part data11_1 0 3450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3458 95 (by decide +kernel)) (Block.ok.part holds11_1 0 3450 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3458 (by decide +kernel))
