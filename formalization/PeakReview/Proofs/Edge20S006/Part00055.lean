module

public import PeakReview.Proofs.Edge20S006.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,707 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3483 516) (Block.add data14_5 (Block.part data14_6 0 363)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3483 516 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 363 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2649 1350) (Block.part data14_4 0 3483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2649 1350 (by decide +kernel)) (Block.ok.part holds14_4 0 3483 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1800 2200) (Block.part data14_3 0 2649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1800 2200 (by decide +kernel)) (Block.ok.part holds14_3 0 2649 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 842 3157) (Block.part data14_2 0 1800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 842 3157 (by decide +kernel)) (Block.ok.part holds14_2 0 1800 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 842 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 3450 496) data13_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3450 496 (by decide +kernel)) holds13_18)

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 2812 1134) (Block.part data13_17 0 3450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2812 1134 (by decide +kernel)) (Block.ok.part holds13_17 0 3450 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 2218 1728) (Block.part data13_16 0 2812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2218 1728 (by decide +kernel)) (Block.ok.part holds13_16 0 2812 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 1649 2297) (Block.part data13_15 0 2218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1649 2297 (by decide +kernel)) (Block.ok.part holds13_15 0 2218 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 1031 2915) (Block.part data13_14 0 1649))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 1031 2915 (by decide +kernel)) (Block.ok.part holds13_14 0 1649 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 362 3584) (Block.part data13_13 0 1031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 362 3584 (by decide +kernel)) (Block.ok.part holds13_13 0 1031 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 3463 483) (Block.add data13_11 (Block.part data13_12 0 362)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3463 483 (by decide +kernel)) (Block.ok.add holds13_11 (Block.ok.part holds13_12 0 362 (by decide +kernel))))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 2587 1358) (Block.part data13_10 0 3463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 2587 1358 (by decide +kernel)) (Block.ok.part holds13_10 0 3463 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1831 2115) (Block.part data13_9 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1831 2115 (by decide +kernel)) (Block.ok.part holds13_9 0 2587 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 1068 2878) (Block.part data13_8 0 1831))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 1068 2878 (by decide +kernel)) (Block.ok.part holds13_8 0 1831 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 219 3727) (Block.part data13_7 0 1068))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 219 3727 (by decide +kernel)) (Block.ok.part holds13_7 0 1068 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3317 629) (Block.add data13_5 (Block.part data13_6 0 219)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3317 629 (by decide +kernel)) (Block.ok.add holds13_5 (Block.ok.part holds13_6 0 219 (by decide +kernel))))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2438 1508) (Block.part data13_4 0 3317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2438 1508 (by decide +kernel)) (Block.ok.part holds13_4 0 3317 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1581 2365) (Block.part data13_3 0 2438))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1581 2365 (by decide +kernel)) (Block.ok.part holds13_3 0 2438 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 747 3199) (Block.part data13_2 0 1581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 747 3199 (by decide +kernel)) (Block.ok.part holds13_2 0 1581 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 747 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.part data12_15 171 3756)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_15 171 3756 (by decide +kernel))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 173 3753) (Block.part data12_15 0 171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 173 3753 (by decide +kernel)) (Block.ok.part holds12_15 0 171 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 138 3788) (Block.part data12_14 0 173))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 138 3788 (by decide +kernel)) (Block.ok.part holds12_14 0 173 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 124 3802) (Block.part data12_13 0 138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 124 3802 (by decide +kernel)) (Block.ok.part holds12_13 0 138 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 3907 20) (Block.add data12_11 (Block.part data12_12 0 124)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 3907 20 (by decide +kernel)) (Block.ok.add holds12_11 (Block.ok.part holds12_12 0 124 (by decide +kernel))))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 3765 161) (Block.part data12_10 0 3907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3765 161 (by decide +kernel)) (Block.ok.part holds12_10 0 3907 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 3429 497) (Block.part data12_9 0 3765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3429 497 (by decide +kernel)) (Block.ok.part holds12_9 0 3765 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 3071 855) (Block.part data12_8 0 3429))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 3071 855 (by decide +kernel)) (Block.ok.part holds12_8 0 3429 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 2697 1229) (Block.part data12_7 0 3071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 2697 1229 (by decide +kernel)) (Block.ok.part holds12_7 0 3071 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 2368 1559) (Block.part data12_6 0 2697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2368 1559 (by decide +kernel)) (Block.ok.part holds12_6 0 2697 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1956 1970) (Block.part data12_5 0 2368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1956 1970 (by decide +kernel)) (Block.ok.part holds12_5 0 2368 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1499 2427) (Block.part data12_4 0 1956))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1499 2427 (by decide +kernel)) (Block.ok.part holds12_4 0 1956 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1043 2883) (Block.part data12_3 0 1499))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1043 2883 (by decide +kernel)) (Block.ok.part holds12_3 0 1499 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 619 3307) (Block.part data12_2 0 1043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 619 3307 (by decide +kernel)) (Block.ok.part holds12_2 0 1043 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 619 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.part data11_14 385 3596)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_14 385 3596 (by decide +kernel))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 791 3190) (Block.part data11_14 0 385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 791 3190 (by decide +kernel)) (Block.ok.part holds11_14 0 385 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 1382 2598) (Block.part data11_13 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1382 2598 (by decide +kernel)) (Block.ok.part holds11_13 0 791 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 1905 2076) (Block.part data11_12 0 1382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 1905 2076 (by decide +kernel)) (Block.ok.part holds11_12 0 1382 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 2318 1662) (Block.part data11_11 0 1905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2318 1662 (by decide +kernel)) (Block.ok.part holds11_11 0 1905 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 2818 1163) (Block.part data11_10 0 2318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2818 1163 (by decide +kernel)) (Block.ok.part holds11_10 0 2318 (by decide +kernel)))
