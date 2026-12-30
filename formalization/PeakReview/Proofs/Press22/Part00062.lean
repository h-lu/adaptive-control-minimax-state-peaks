module

public import PeakReview.Proofs.Press22.Part00056

/-! Terminal root 22. The kernel checks every transition on 145,913 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_31 : Block.ok 22 data32_31 :=
  Block.pass (b := (Block.add (Block.part data33_33 4081 1) (Block.add data33_34 (Block.part data33_35 0 360)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_33 4081 1 (by decide +kernel)) (Block.ok.add holds33_34 (Block.ok.part holds33_35 0 360 (by decide +kernel))))

theorem holds32_30 : Block.ok 22 data32_30 :=
  Block.pass (b := (Block.add (Block.part data33_32 3597 485) (Block.part data33_33 0 4081))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_32 3597 485 (by decide +kernel)) (Block.ok.part holds33_33 0 4081 (by decide +kernel)))

theorem holds32_29 : Block.ok 22 data32_29 :=
  Block.pass (b := (Block.add (Block.part data33_31 3133 950) (Block.part data33_32 0 3597))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_31 3133 950 (by decide +kernel)) (Block.ok.part holds33_32 0 3597 (by decide +kernel)))

theorem holds32_28 : Block.ok 22 data32_28 :=
  Block.pass (b := (Block.add (Block.part data33_30 2730 1352) (Block.part data33_31 0 3133))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_30 2730 1352 (by decide +kernel)) (Block.ok.part holds33_31 0 3133 (by decide +kernel)))

theorem holds32_27 : Block.ok 22 data32_27 :=
  Block.pass (b := (Block.add (Block.part data33_29 2272 1810) (Block.part data33_30 0 2730))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_29 2272 1810 (by decide +kernel)) (Block.ok.part holds33_30 0 2730 (by decide +kernel)))

theorem holds32_26 : Block.ok 22 data32_26 :=
  Block.pass (b := (Block.add (Block.part data33_28 1810 2272) (Block.part data33_29 0 2272))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_28 1810 2272 (by decide +kernel)) (Block.ok.part holds33_29 0 2272 (by decide +kernel)))

theorem holds32_25 : Block.ok 22 data32_25 :=
  Block.pass (b := (Block.add (Block.part data33_27 1347 2735) (Block.part data33_28 0 1810))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_27 1347 2735 (by decide +kernel)) (Block.ok.part holds33_28 0 1810 (by decide +kernel)))

theorem holds32_24 : Block.ok 22 data32_24 :=
  Block.pass (b := (Block.add (Block.part data33_26 853 3230) (Block.part data33_27 0 1347))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_26 853 3230 (by decide +kernel)) (Block.ok.part holds33_27 0 1347 (by decide +kernel)))

theorem holds32_23 : Block.ok 22 data32_23 :=
  Block.pass (b := (Block.add (Block.part data33_25 421 3661) (Block.part data33_26 0 853))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_25 421 3661 (by decide +kernel)) (Block.ok.part holds33_26 0 853 (by decide +kernel)))

theorem holds32_22 : Block.ok 22 data32_22 :=
  Block.pass (b := (Block.add (Block.part data33_24 123 3959) (Block.part data33_25 0 421))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_24 123 3959 (by decide +kernel)) (Block.ok.part holds33_25 0 421 (by decide +kernel)))

theorem holds32_21 : Block.ok 22 data32_21 :=
  Block.pass (b := (Block.add (Block.part data33_22 3956 127) (Block.add data33_23 (Block.part data33_24 0 123)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_22 3956 127 (by decide +kernel)) (Block.ok.add holds33_23 (Block.ok.part holds33_24 0 123 (by decide +kernel))))

theorem holds32_20 : Block.ok 22 data32_20 :=
  Block.pass (b := (Block.add (Block.part data33_21 3777 305) (Block.part data33_22 0 3956))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_21 3777 305 (by decide +kernel)) (Block.ok.part holds33_22 0 3956 (by decide +kernel)))

theorem holds32_19 : Block.ok 22 data32_19 :=
  Block.pass (b := (Block.add (Block.part data33_20 3479 603) (Block.part data33_21 0 3777))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_20 3479 603 (by decide +kernel)) (Block.ok.part holds33_21 0 3777 (by decide +kernel)))

theorem holds32_18 : Block.ok 22 data32_18 :=
  Block.pass (b := (Block.add (Block.part data33_19 3265 817) (Block.part data33_20 0 3479))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_19 3265 817 (by decide +kernel)) (Block.ok.part holds33_20 0 3479 (by decide +kernel)))

theorem holds32_17 : Block.ok 22 data32_17 :=
  Block.pass (b := (Block.add (Block.part data33_18 3037 1045) (Block.part data33_19 0 3265))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_18 3037 1045 (by decide +kernel)) (Block.ok.part holds33_19 0 3265 (by decide +kernel)))

theorem holds32_16 : Block.ok 22 data32_16 :=
  Block.pass (b := (Block.add (Block.part data33_17 2637 1446) (Block.part data33_18 0 3037))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_17 2637 1446 (by decide +kernel)) (Block.ok.part holds33_18 0 3037 (by decide +kernel)))

theorem holds32_15 : Block.ok 22 data32_15 :=
  Block.pass (b := (Block.add (Block.part data33_16 2256 1826) (Block.part data33_17 0 2637))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_16 2256 1826 (by decide +kernel)) (Block.ok.part holds33_17 0 2637 (by decide +kernel)))

theorem holds32_14 : Block.ok 22 data32_14 :=
  Block.pass (b := (Block.add (Block.part data33_15 1941 2141) (Block.part data33_16 0 2256))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_15 1941 2141 (by decide +kernel)) (Block.ok.part holds33_16 0 2256 (by decide +kernel)))

theorem holds32_13 : Block.ok 22 data32_13 :=
  Block.pass (b := (Block.add (Block.part data33_14 1619 2463) (Block.part data33_15 0 1941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_14 1619 2463 (by decide +kernel)) (Block.ok.part holds33_15 0 1941 (by decide +kernel)))

theorem holds32_12 : Block.ok 22 data32_12 :=
  Block.pass (b := (Block.add (Block.part data33_13 1160 2923) (Block.part data33_14 0 1619))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_13 1160 2923 (by decide +kernel)) (Block.ok.part holds33_14 0 1619 (by decide +kernel)))

theorem holds32_11 : Block.ok 22 data32_11 :=
  Block.pass (b := (Block.add (Block.part data33_12 561 3521) (Block.part data33_13 0 1160))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_12 561 3521 (by decide +kernel)) (Block.ok.part holds33_13 0 1160 (by decide +kernel)))

theorem holds32_10 : Block.ok 22 data32_10 :=
  Block.pass (b := (Block.add (Block.part data33_10 4060 22) (Block.add data33_11 (Block.part data33_12 0 561)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_10 4060 22 (by decide +kernel)) (Block.ok.add holds33_11 (Block.ok.part holds33_12 0 561 (by decide +kernel))))

theorem holds32_9 : Block.ok 22 data32_9 :=
  Block.pass (b := (Block.add (Block.part data33_9 3407 675) (Block.part data33_10 0 4060))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_9 3407 675 (by decide +kernel)) (Block.ok.part holds33_10 0 4060 (by decide +kernel)))

theorem holds32_8 : Block.ok 22 data32_8 :=
  Block.pass (b := (Block.add (Block.part data33_8 2788 1295) (Block.part data33_9 0 3407))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_8 2788 1295 (by decide +kernel)) (Block.ok.part holds33_9 0 3407 (by decide +kernel)))

theorem holds32_7 : Block.ok 22 data32_7 :=
  Block.pass (b := (Block.add (Block.part data33_7 2225 1857) (Block.part data33_8 0 2788))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_7 2225 1857 (by decide +kernel)) (Block.ok.part holds33_8 0 2788 (by decide +kernel)))

theorem holds32_6 : Block.ok 22 data32_6 :=
  Block.pass (b := (Block.add (Block.part data33_6 1668 2414) (Block.part data33_7 0 2225))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_6 1668 2414 (by decide +kernel)) (Block.ok.part holds33_7 0 2225 (by decide +kernel)))

theorem holds32_5 : Block.ok 22 data32_5 :=
  Block.pass (b := (Block.add (Block.part data33_5 1136 2946) (Block.part data33_6 0 1668))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_5 1136 2946 (by decide +kernel)) (Block.ok.part holds33_6 0 1668 (by decide +kernel)))

theorem holds32_4 : Block.ok 22 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_4 773 3310) (Block.part data33_5 0 1136))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_4 773 3310 (by decide +kernel)) (Block.ok.part holds33_5 0 1136 (by decide +kernel)))

theorem holds32_3 : Block.ok 22 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_3 526 3556) (Block.part data33_4 0 773))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 526 3556 (by decide +kernel)) (Block.ok.part holds33_4 0 773 (by decide +kernel)))

theorem holds32_2 : Block.ok 22 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_2 202 3880) (Block.part data33_3 0 526))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 202 3880 (by decide +kernel)) (Block.ok.part holds33_3 0 526 (by decide +kernel)))

theorem holds32_1 : Block.ok 22 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_1 45 4037) (Block.part data33_2 0 202))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 45 4037 (by decide +kernel)) (Block.ok.part holds33_2 0 202 (by decide +kernel)))

theorem holds32_0 : Block.ok 22 data32_0 :=
  Block.pass (b := (Block.add data33_0 (Block.part data33_1 0 45))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds33_0 (Block.ok.part holds33_1 0 45 (by decide +kernel)))

theorem holds31_62 : Block.ok 22 data31_62 :=
  Block.pass (b := (Block.part data32_61 930 3126)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_61 930 3126 (by decide +kernel))

theorem holds31_61 : Block.ok 22 data31_61 :=
  Block.pass (b := (Block.add (Block.part data32_60 1594 2461) (Block.part data32_61 0 930))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_60 1594 2461 (by decide +kernel)) (Block.ok.part holds32_61 0 930 (by decide +kernel)))

theorem holds31_60 : Block.ok 22 data31_60 :=
  Block.pass (b := (Block.add (Block.part data32_59 1997 2059) (Block.part data32_60 0 1594))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_59 1997 2059 (by decide +kernel)) (Block.ok.part holds32_60 0 1594 (by decide +kernel)))

theorem holds31_59 : Block.ok 22 data31_59 :=
  Block.pass (b := (Block.add (Block.part data32_58 2358 1697) (Block.part data32_59 0 1997))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_58 2358 1697 (by decide +kernel)) (Block.ok.part holds32_59 0 1997 (by decide +kernel)))
