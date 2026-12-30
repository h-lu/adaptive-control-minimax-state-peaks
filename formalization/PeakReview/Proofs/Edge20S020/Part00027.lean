module

public import PeakReview.Proofs.Edge20S020.Part00020

/-! Terminal root 20. The kernel checks every transition on 160,758 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 787 2910) (Block.part data14_2 0 1810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 787 2910 (by decide +kernel)) (Block.ok.part holds14_2 0 1810 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 787 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3858 113) data13_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3858 113 (by decide +kernel)) holds13_8)

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3415 556) (Block.part data13_7 0 3858))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3415 556 (by decide +kernel)) (Block.ok.part holds13_7 0 3858 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2815 1156) (Block.part data13_6 0 3415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2815 1156 (by decide +kernel)) (Block.ok.part holds13_6 0 3415 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2093 1878) (Block.part data13_5 0 2815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2093 1878 (by decide +kernel)) (Block.ok.part holds13_5 0 2815 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1513 2458) (Block.part data13_4 0 2093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1513 2458 (by decide +kernel)) (Block.ok.part holds13_4 0 2093 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1036 2935) (Block.part data13_3 0 1513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1036 2935 (by decide +kernel)) (Block.ok.part holds13_3 0 1513 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 504 3467) (Block.part data13_2 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 504 3467 (by decide +kernel)) (Block.ok.part holds13_2 0 1036 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 504 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.part data12_7 178 3805)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_7 178 3805 (by decide +kernel))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 212 3770) (Block.part data12_7 0 178))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 212 3770 (by decide +kernel)) (Block.ok.part holds12_7 0 178 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 59 3923) (Block.part data12_6 0 212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 59 3923 (by decide +kernel)) (Block.ok.part holds12_6 0 212 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 3979 3) (Block.add data12_4 (Block.part data12_5 0 59)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3979 3 (by decide +kernel)) (Block.ok.add holds12_4 (Block.ok.part holds12_5 0 59 (by decide +kernel))))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 3924 58) (Block.part data12_3 0 3979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3924 58 (by decide +kernel)) (Block.ok.part holds12_3 0 3979 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3900 82) (Block.part data12_2 0 3924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3900 82 (by decide +kernel)) (Block.ok.part holds12_2 0 3924 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3873 109) (Block.part data12_1 0 3900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3873 109 (by decide +kernel)) (Block.ok.part holds12_1 0 3900 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3873)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3873 (by decide +kernel))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.part data11_7 457 3497)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 457 3497 (by decide +kernel))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 948 3006) (Block.part data11_7 0 457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 948 3006 (by decide +kernel)) (Block.ok.part holds11_7 0 457 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 1349 2605) (Block.part data11_6 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1349 2605 (by decide +kernel)) (Block.ok.part holds11_6 0 948 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 1862 2092) (Block.part data11_5 0 1349))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1862 2092 (by decide +kernel)) (Block.ok.part holds11_5 0 1349 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 2241 1713) (Block.part data11_4 0 1862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2241 1713 (by decide +kernel)) (Block.ok.part holds11_4 0 1862 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 2683 1271) (Block.part data11_3 0 2241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2683 1271 (by decide +kernel)) (Block.ok.part holds11_3 0 2241 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3041 913) (Block.part data11_2 0 2683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3041 913 (by decide +kernel)) (Block.ok.part holds11_2 0 2683 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3416 537) (Block.part data11_1 0 3041))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3416 537 (by decide +kernel)) (Block.ok.part holds11_1 0 3041 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3416)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3416 (by decide +kernel))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3624 22) data10_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3624 22 (by decide +kernel)) holds10_8)

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.part data10_7 121 3503)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 121 3503 (by decide +kernel))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 129 3517) (Block.part data10_7 0 121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 129 3517 (by decide +kernel)) (Block.ok.part holds10_7 0 121 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 92 3554) (Block.part data10_6 0 129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 92 3554 (by decide +kernel)) (Block.ok.part holds10_6 0 129 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3591 55) (Block.add data10_4 (Block.part data10_5 0 92)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3591 55 (by decide +kernel)) (Block.ok.add holds10_4 (Block.ok.part holds10_5 0 92 (by decide +kernel))))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3479 167) (Block.part data10_3 0 3591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3479 167 (by decide +kernel)) (Block.ok.part holds10_3 0 3591 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3469 177) (Block.part data10_2 0 3479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3469 177 (by decide +kernel)) (Block.ok.part holds10_2 0 3479 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3460 185) (Block.part data10_1 0 3469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3460 185 (by decide +kernel)) (Block.ok.part holds10_1 0 3469 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3460)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3460 (by decide +kernel))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 2777 830) data9_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2777 830 (by decide +kernel)) holds9_8)

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 1836 1771) (Block.part data9_7 0 2777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1836 1771 (by decide +kernel)) (Block.ok.part holds9_7 0 2777 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 850 2758) (Block.part data9_6 0 1836))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 850 2758 (by decide +kernel)) (Block.ok.part holds9_6 0 1836 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 3379 228) (Block.add data9_4 (Block.part data9_5 0 850)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3379 228 (by decide +kernel)) (Block.ok.add holds9_4 (Block.ok.part holds9_5 0 850 (by decide +kernel))))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2279 1329) (Block.part data9_3 0 3379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2279 1329 (by decide +kernel)) (Block.ok.part holds9_3 0 3379 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1121 2486) (Block.part data9_2 0 2279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1121 2486 (by decide +kernel)) (Block.ok.part holds9_2 0 2279 (by decide +kernel)))
