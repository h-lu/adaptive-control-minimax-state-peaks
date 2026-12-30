module

public import PeakReview.Proofs.Edge16S096.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,960 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_43 1341 2661) (Block.part data22_44 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 1341 2661 (by decide +kernel)) (Block.ok.part holds22_44 0 1582 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_42 1077 2924) (Block.part data22_43 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1077 2924 (by decide +kernel)) (Block.ok.part holds22_43 0 1341 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_41 797 3205) (Block.part data22_42 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 797 3205 (by decide +kernel)) (Block.ok.part holds22_42 0 1077 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_40 807 3195) (Block.part data22_41 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 807 3195 (by decide +kernel)) (Block.ok.part holds22_41 0 797 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_39 587 3414) (Block.part data22_40 0 807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 587 3414 (by decide +kernel)) (Block.ok.part holds22_40 0 807 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 422 3580) (Block.part data22_39 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 422 3580 (by decide +kernel)) (Block.ok.part holds22_39 0 587 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 47 3954) (Block.part data22_38 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 47 3954 (by decide +kernel)) (Block.ok.part holds22_38 0 422 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_35 3675 326) (Block.add data22_36 (Block.part data22_37 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3675 326 (by decide +kernel)) (Block.ok.add holds22_36 (Block.ok.part holds22_37 0 47 (by decide +kernel))))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_34 3491 511) (Block.part data22_35 0 3675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3491 511 (by decide +kernel)) (Block.ok.part holds22_35 0 3675 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_33 3038 964) (Block.part data22_34 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3038 964 (by decide +kernel)) (Block.ok.part holds22_34 0 3491 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_32 2682 1319) (Block.part data22_33 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2682 1319 (by decide +kernel)) (Block.ok.part holds22_33 0 3038 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_31 2857 1145) (Block.part data22_32 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 2857 1145 (by decide +kernel)) (Block.ok.part holds22_32 0 2682 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_30 3113 888) (Block.part data22_31 0 2857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3113 888 (by decide +kernel)) (Block.ok.part holds22_31 0 2857 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_29 3159 843) (Block.part data22_30 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3159 843 (by decide +kernel)) (Block.ok.part holds22_30 0 3113 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_28 3313 688) (Block.part data22_29 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3313 688 (by decide +kernel)) (Block.ok.part holds22_29 0 3159 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 3559 443) (Block.part data22_28 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 3559 443 (by decide +kernel)) (Block.ok.part holds22_28 0 3313 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 3687 315) (Block.part data22_27 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3687 315 (by decide +kernel)) (Block.ok.part holds22_27 0 3559 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_25 3555 446) (Block.part data22_26 0 3687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3555 446 (by decide +kernel)) (Block.ok.part holds22_26 0 3687 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_24 3374 628) (Block.part data22_25 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3374 628 (by decide +kernel)) (Block.ok.part holds22_25 0 3555 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_23 3124 877) (Block.part data22_24 0 3374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3124 877 (by decide +kernel)) (Block.ok.part holds22_24 0 3374 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 3024 978) (Block.part data22_23 0 3124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3024 978 (by decide +kernel)) (Block.ok.part holds22_23 0 3124 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 3150 851) (Block.part data22_22 0 3024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3150 851 (by decide +kernel)) (Block.ok.part holds22_22 0 3024 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 3448 554) (Block.part data22_21 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3448 554 (by decide +kernel)) (Block.ok.part holds22_21 0 3150 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 3767 235) (Block.part data22_20 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3767 235 (by decide +kernel)) (Block.ok.part holds22_20 0 3448 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 3967 34) (Block.part data22_19 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3967 34 (by decide +kernel)) (Block.ok.part holds22_19 0 3767 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.part data22_18 337 3630)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 337 3630 (by decide +kernel))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 666 3336) (Block.part data22_18 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 666 3336 (by decide +kernel)) (Block.ok.part holds22_18 0 337 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 934 3067) (Block.part data22_17 0 666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 934 3067 (by decide +kernel)) (Block.ok.part holds22_17 0 666 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 1233 2769) (Block.part data22_16 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1233 2769 (by decide +kernel)) (Block.ok.part holds22_16 0 934 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 1750 2251) (Block.part data22_15 0 1233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1750 2251 (by decide +kernel)) (Block.ok.part holds22_15 0 1233 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 2331 1671) (Block.part data22_14 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2331 1671 (by decide +kernel)) (Block.ok.part holds22_14 0 1750 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 3008 994) (Block.part data22_13 0 2331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3008 994 (by decide +kernel)) (Block.ok.part holds22_13 0 2331 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 3743 258) (Block.part data22_12 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3743 258 (by decide +kernel)) (Block.ok.part holds22_12 0 3008 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_11 430 3313)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 430 3313 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 967 3035) (Block.part data22_11 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 967 3035 (by decide +kernel)) (Block.ok.part holds22_11 0 430 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1508 2493) (Block.part data22_10 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1508 2493 (by decide +kernel)) (Block.ok.part holds22_10 0 967 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 2118 1884) (Block.part data22_9 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2118 1884 (by decide +kernel)) (Block.ok.part holds22_9 0 1508 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2822 1179) (Block.part data22_8 0 2118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2822 1179 (by decide +kernel)) (Block.ok.part holds22_8 0 2118 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 3658 344) (Block.part data22_7 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3658 344 (by decide +kernel)) (Block.ok.part holds22_7 0 2822 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_6 546 3112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 546 3112 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1232 2770) (Block.part data22_6 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1232 2770 (by decide +kernel)) (Block.ok.part holds22_6 0 546 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 1928 2073) (Block.part data22_5 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1928 2073 (by decide +kernel)) (Block.ok.part holds22_5 0 1232 (by decide +kernel)))
