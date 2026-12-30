module

public import PeakReview.Proofs.Edge20S021.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,470 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 923 3008) (Block.part data20_9 0 97))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 923 3008 (by decide +kernel)) (Block.ok.part holds20_9 0 97 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 1751 2179) (Block.part data20_8 0 923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1751 2179 (by decide +kernel)) (Block.ok.part holds20_8 0 923 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 2738 1193) (Block.part data20_7 0 1751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2738 1193 (by decide +kernel)) (Block.ok.part holds20_7 0 1751 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 3507 424) (Block.part data20_6 0 2738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3507 424 (by decide +kernel)) (Block.ok.part holds20_6 0 2738 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.part data20_5 299 3208)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 299 3208 (by decide +kernel))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 944 2987) (Block.part data20_5 0 299))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 944 2987 (by decide +kernel)) (Block.ok.part holds20_5 0 299 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1534 2397) (Block.part data20_4 0 944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1534 2397 (by decide +kernel)) (Block.ok.part holds20_4 0 944 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2105 1826) (Block.part data20_3 0 1534))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2105 1826 (by decide +kernel)) (Block.ok.part holds20_3 0 1534 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2622 1309) (Block.part data20_2 0 2105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2622 1309 (by decide +kernel)) (Block.ok.part holds20_2 0 2105 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3109 821) (Block.part data20_1 0 2622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3109 821 (by decide +kernel)) (Block.ok.part holds20_1 0 2622 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3109)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3109 (by decide +kernel))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_17 318 3709)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_17 318 3709 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_16 498 3529) (Block.part data19_17 0 318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 498 3529 (by decide +kernel)) (Block.ok.part holds19_17 0 318 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_15 744 3283) (Block.part data19_16 0 498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 744 3283 (by decide +kernel)) (Block.ok.part holds19_16 0 498 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_14 781 3246) (Block.part data19_15 0 744))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 781 3246 (by decide +kernel)) (Block.ok.part holds19_15 0 744 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_13 1096 2931) (Block.part data19_14 0 781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1096 2931 (by decide +kernel)) (Block.ok.part holds19_14 0 781 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_12 1494 2533) (Block.part data19_13 0 1096))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1494 2533 (by decide +kernel)) (Block.ok.part holds19_13 0 1096 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 1905 2122) (Block.part data19_12 0 1494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1905 2122 (by decide +kernel)) (Block.ok.part holds19_12 0 1494 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 2498 1529) (Block.part data19_11 0 1905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2498 1529 (by decide +kernel)) (Block.ok.part holds19_11 0 1905 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 3086 940) (Block.part data19_10 0 2498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3086 940 (by decide +kernel)) (Block.ok.part holds19_10 0 2498 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 3722 305) (Block.part data19_9 0 3086))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3722 305 (by decide +kernel)) (Block.ok.part holds19_9 0 3086 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_8 330 3392)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 330 3392 (by decide +kernel))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 848 3179) (Block.part data19_8 0 330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 848 3179 (by decide +kernel)) (Block.ok.part holds19_8 0 330 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 1308 2719) (Block.part data19_7 0 848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1308 2719 (by decide +kernel)) (Block.ok.part holds19_7 0 848 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 1830 2197) (Block.part data19_6 0 1308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1830 2197 (by decide +kernel)) (Block.ok.part holds19_6 0 1308 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 2327 1700) (Block.part data19_5 0 1830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2327 1700 (by decide +kernel)) (Block.ok.part holds19_5 0 1830 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2753 1274) (Block.part data19_4 0 2327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2753 1274 (by decide +kernel)) (Block.ok.part holds19_4 0 2327 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3089 938) (Block.part data19_3 0 2753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3089 938 (by decide +kernel)) (Block.ok.part holds19_3 0 2753 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3298 729) (Block.part data19_2 0 3089))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3298 729 (by decide +kernel)) (Block.ok.part holds19_2 0 3089 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3496 530) (Block.part data19_1 0 3298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3496 530 (by decide +kernel)) (Block.ok.part holds19_1 0 3298 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3496)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3496 (by decide +kernel))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 3794 74) data18_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3794 74 (by decide +kernel)) holds18_19)

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 3244 625) (Block.part data18_18 0 3794))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3244 625 (by decide +kernel)) (Block.ok.part holds18_18 0 3794 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 2735 1133) (Block.part data18_17 0 3244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2735 1133 (by decide +kernel)) (Block.ok.part holds18_17 0 3244 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 2156 1712) (Block.part data18_16 0 2735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2156 1712 (by decide +kernel)) (Block.ok.part holds18_16 0 2735 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 1581 2288) (Block.part data18_15 0 2156))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1581 2288 (by decide +kernel)) (Block.ok.part holds18_15 0 2156 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 1090 2778) (Block.part data18_14 0 1581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1090 2778 (by decide +kernel)) (Block.ok.part holds18_14 0 1581 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 589 3280) (Block.part data18_13 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 589 3280 (by decide +kernel)) (Block.ok.part holds18_13 0 1090 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 98 3770) (Block.part data18_12 0 589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 98 3770 (by decide +kernel)) (Block.ok.part holds18_12 0 589 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 3718 151) (Block.add data18_10 (Block.part data18_11 0 98)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3718 151 (by decide +kernel)) (Block.ok.add holds18_10 (Block.ok.part holds18_11 0 98 (by decide +kernel))))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 3418 450) (Block.part data18_9 0 3718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3418 450 (by decide +kernel)) (Block.ok.part holds18_9 0 3718 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3315 554) (Block.part data18_8 0 3418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3315 554 (by decide +kernel)) (Block.ok.part holds18_8 0 3418 (by decide +kernel)))
