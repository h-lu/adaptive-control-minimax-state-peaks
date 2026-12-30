module

public import PeakReview.Proofs.Edge20S017.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,757 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_33 : Block.ok 20 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_31 1614 2398) (Block.part data22_32 0 986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1614 2398 (by decide +kernel)) (Block.ok.part holds22_32 0 986 (by decide +kernel)))

theorem holds21_32 : Block.ok 20 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_30 2255 1757) (Block.part data22_31 0 1614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2255 1757 (by decide +kernel)) (Block.ok.part holds22_31 0 1614 (by decide +kernel)))

theorem holds21_31 : Block.ok 20 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_29 3105 907) (Block.part data22_30 0 2255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3105 907 (by decide +kernel)) (Block.ok.part holds22_30 0 2255 (by decide +kernel)))

theorem holds21_30 : Block.ok 20 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_28 3956 56) (Block.part data22_29 0 3105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3956 56 (by decide +kernel)) (Block.ok.part holds22_29 0 3105 (by decide +kernel)))

theorem holds21_29 : Block.ok 20 data21_29 :=
  Block.pass (b := (Block.part data22_28 463 3493)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_28 463 3493 (by decide +kernel))

theorem holds21_28 : Block.ok 20 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_27 836 3176) (Block.part data22_28 0 463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 836 3176 (by decide +kernel)) (Block.ok.part holds22_28 0 463 (by decide +kernel)))

theorem holds21_27 : Block.ok 20 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_26 839 3173) (Block.part data22_27 0 836))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 839 3173 (by decide +kernel)) (Block.ok.part holds22_27 0 836 (by decide +kernel)))

theorem holds21_26 : Block.ok 20 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_25 777 3235) (Block.part data22_26 0 839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 777 3235 (by decide +kernel)) (Block.ok.part holds22_26 0 839 (by decide +kernel)))

theorem holds21_25 : Block.ok 20 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_24 665 3347) (Block.part data22_25 0 777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 665 3347 (by decide +kernel)) (Block.ok.part holds22_25 0 777 (by decide +kernel)))

theorem holds21_24 : Block.ok 20 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_23 504 3509) (Block.part data22_24 0 665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 504 3509 (by decide +kernel)) (Block.ok.part holds22_24 0 665 (by decide +kernel)))

theorem holds21_23 : Block.ok 20 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_22 270 3742) (Block.part data22_23 0 504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 270 3742 (by decide +kernel)) (Block.ok.part holds22_23 0 504 (by decide +kernel)))

theorem holds21_22 : Block.ok 20 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 3939 73) (Block.add data22_21 (Block.part data22_22 0 270)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3939 73 (by decide +kernel)) (Block.ok.add holds22_21 (Block.ok.part holds22_22 0 270 (by decide +kernel))))

theorem holds21_21 : Block.ok 20 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 3619 393) (Block.part data22_20 0 3939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3619 393 (by decide +kernel)) (Block.ok.part holds22_20 0 3939 (by decide +kernel)))

theorem holds21_20 : Block.ok 20 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 3646 366) (Block.part data22_19 0 3619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3646 366 (by decide +kernel)) (Block.ok.part holds22_19 0 3619 (by decide +kernel)))

theorem holds21_19 : Block.ok 20 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 3808 204) (Block.part data22_18 0 3646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3808 204 (by decide +kernel)) (Block.ok.part holds22_18 0 3646 (by decide +kernel)))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 3606 406) (Block.part data22_17 0 3808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3606 406 (by decide +kernel)) (Block.ok.part holds22_17 0 3808 (by decide +kernel)))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 3211 801) (Block.part data22_16 0 3606))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3211 801 (by decide +kernel)) (Block.ok.part holds22_16 0 3606 (by decide +kernel)))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 3016 996) (Block.part data22_15 0 3211))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3016 996 (by decide +kernel)) (Block.ok.part holds22_15 0 3211 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 2920 1092) (Block.part data22_14 0 3016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2920 1092 (by decide +kernel)) (Block.ok.part holds22_14 0 3016 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 2892 1120) (Block.part data22_13 0 2920))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2892 1120 (by decide +kernel)) (Block.ok.part holds22_13 0 2920 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 3038 975) (Block.part data22_12 0 2892))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3038 975 (by decide +kernel)) (Block.ok.part holds22_12 0 2892 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 3210 802) (Block.part data22_11 0 3038))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3210 802 (by decide +kernel)) (Block.ok.part holds22_11 0 3038 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 3258 754) (Block.part data22_10 0 3210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3258 754 (by decide +kernel)) (Block.ok.part holds22_10 0 3210 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3442 570) (Block.part data22_9 0 3258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3442 570 (by decide +kernel)) (Block.ok.part holds22_9 0 3258 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 3884 128) (Block.part data22_8 0 3442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3884 128 (by decide +kernel)) (Block.ok.part holds22_8 0 3442 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.part data22_7 249 3635)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 249 3635 (by decide +kernel))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 631 3381) (Block.part data22_7 0 249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 631 3381 (by decide +kernel)) (Block.ok.part holds22_7 0 249 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1101 2911) (Block.part data22_6 0 631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1101 2911 (by decide +kernel)) (Block.ok.part holds22_6 0 631 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1653 2359) (Block.part data22_5 0 1101))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1653 2359 (by decide +kernel)) (Block.ok.part holds22_5 0 1101 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2174 1838) (Block.part data22_4 0 1653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2174 1838 (by decide +kernel)) (Block.ok.part holds22_4 0 1653 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2533 1479) (Block.part data22_3 0 2174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2533 1479 (by decide +kernel)) (Block.ok.part holds22_3 0 2174 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2880 1132) (Block.part data22_2 0 2533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2880 1132 (by decide +kernel)) (Block.ok.part holds22_2 0 2533 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3419 593) (Block.part data22_1 0 2880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3419 593 (by decide +kernel)) (Block.ok.part holds22_1 0 2880 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3419)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3419 (by decide +kernel))

theorem holds20_44 : Block.ok 20 data20_44 :=
  Block.pass (b := (Block.part data21_39 1369 2578)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_39 1369 2578 (by decide +kernel))

theorem holds20_43 : Block.ok 20 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_38 2628 1319) (Block.part data21_39 0 1369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2628 1319 (by decide +kernel)) (Block.ok.part holds21_39 0 1369 (by decide +kernel)))

theorem holds20_42 : Block.ok 20 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_37 3757 190) (Block.part data21_38 0 2628))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3757 190 (by decide +kernel)) (Block.ok.part holds21_38 0 2628 (by decide +kernel)))

theorem holds20_41 : Block.ok 20 data20_41 :=
  Block.pass (b := (Block.part data21_37 1013 2744)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_37 1013 2744 (by decide +kernel))

theorem holds20_40 : Block.ok 20 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_36 2690 1256) (Block.part data21_37 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 2690 1256 (by decide +kernel)) (Block.ok.part holds21_37 0 1013 (by decide +kernel)))

theorem holds20_39 : Block.ok 20 data20_39 :=
  Block.pass (b := (Block.part data21_36 604 2086)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_36 604 2086 (by decide +kernel))

theorem holds20_38 : Block.ok 20 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 2275 1672) (Block.part data21_36 0 604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2275 1672 (by decide +kernel)) (Block.ok.part holds21_36 0 604 (by decide +kernel)))

theorem holds20_37 : Block.ok 20 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 3584 363) (Block.part data21_35 0 2275))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3584 363 (by decide +kernel)) (Block.ok.part holds21_35 0 2275 (by decide +kernel)))
