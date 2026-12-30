module

public import PeakReview.Proofs.Edge20S013.Part00055

/-! Terminal root 20. The kernel checks every transition on 167,270 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1535 2474) (Block.part data16_5 0 1885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1535 2474 (by decide +kernel)) (Block.ok.part holds16_5 0 1885 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1232 2777) (Block.part data16_4 0 1535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1232 2777 (by decide +kernel)) (Block.ok.part holds16_4 0 1535 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 902 3107) (Block.part data16_3 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 902 3107 (by decide +kernel)) (Block.ok.part holds16_3 0 1232 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 512 3497) (Block.part data16_2 0 902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 512 3497 (by decide +kernel)) (Block.ok.part holds16_2 0 902 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 512))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 512 (by decide +kernel)))

theorem holds14_35 : Block.ok 20 data14_35 :=
  Block.pass (b := (Block.add (Block.part data15_44 2845 1114) data15_45)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_44 2845 1114 (by decide +kernel)) holds15_45)

theorem holds14_34 : Block.ok 20 data14_34 :=
  Block.pass (b := (Block.add (Block.part data15_43 1700 2258) (Block.part data15_44 0 2845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_43 1700 2258 (by decide +kernel)) (Block.ok.part holds15_44 0 2845 (by decide +kernel)))

theorem holds14_33 : Block.ok 20 data14_33 :=
  Block.pass (b := (Block.add (Block.part data15_42 501 3458) (Block.part data15_43 0 1700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_42 501 3458 (by decide +kernel)) (Block.ok.part holds15_43 0 1700 (by decide +kernel)))

theorem holds14_32 : Block.ok 20 data14_32 :=
  Block.pass (b := (Block.add (Block.part data15_40 3374 585) (Block.add data15_41 (Block.part data15_42 0 501)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_40 3374 585 (by decide +kernel)) (Block.ok.add holds15_41 (Block.ok.part holds15_42 0 501 (by decide +kernel))))

theorem holds14_31 : Block.ok 20 data14_31 :=
  Block.pass (b := (Block.add (Block.part data15_39 2318 1640) (Block.part data15_40 0 3374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_39 2318 1640 (by decide +kernel)) (Block.ok.part holds15_40 0 3374 (by decide +kernel)))

theorem holds14_30 : Block.ok 20 data14_30 :=
  Block.pass (b := (Block.add (Block.part data15_38 1222 2737) (Block.part data15_39 0 2318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_38 1222 2737 (by decide +kernel)) (Block.ok.part holds15_39 0 2318 (by decide +kernel)))

theorem holds14_29 : Block.ok 20 data14_29 :=
  Block.pass (b := (Block.add (Block.part data15_37 107 3851) (Block.part data15_38 0 1222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 107 3851 (by decide +kernel)) (Block.ok.part holds15_38 0 1222 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_35 2900 1058) (Block.add data15_36 (Block.part data15_37 0 107)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 2900 1058 (by decide +kernel)) (Block.ok.add holds15_36 (Block.ok.part holds15_37 0 107 (by decide +kernel))))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_34 1796 2163) (Block.part data15_35 0 2900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 1796 2163 (by decide +kernel)) (Block.ok.part holds15_35 0 2900 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_33 574 3384) (Block.part data15_34 0 1796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 574 3384 (by decide +kernel)) (Block.ok.part holds15_34 0 1796 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_31 3281 677) (Block.add data15_32 (Block.part data15_33 0 574)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 3281 677 (by decide +kernel)) (Block.ok.add holds15_32 (Block.ok.part holds15_33 0 574 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_30 2091 1868) (Block.part data15_31 0 3281))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 2091 1868 (by decide +kernel)) (Block.ok.part holds15_31 0 3281 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_29 893 3065) (Block.part data15_30 0 2091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 893 3065 (by decide +kernel)) (Block.ok.part holds15_30 0 2091 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 3664 294) (Block.add data15_28 (Block.part data15_29 0 893)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 3664 294 (by decide +kernel)) (Block.ok.add holds15_28 (Block.ok.part holds15_29 0 893 (by decide +kernel))))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_26 2498 1461) (Block.part data15_27 0 3664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2498 1461 (by decide +kernel)) (Block.ok.part holds15_27 0 3664 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_25 1434 2524) (Block.part data15_26 0 2498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 1434 2524 (by decide +kernel)) (Block.ok.part holds15_26 0 2498 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_24 404 3555) (Block.part data15_25 0 1434))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 404 3555 (by decide +kernel)) (Block.ok.part holds15_25 0 1434 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_22 3426 533) (Block.add data15_23 (Block.part data15_24 0 404)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 3426 533 (by decide +kernel)) (Block.ok.add holds15_23 (Block.ok.part holds15_24 0 404 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_21 2505 1454) (Block.part data15_22 0 3426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 2505 1454 (by decide +kernel)) (Block.ok.part holds15_22 0 3426 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 1455 2503) (Block.part data15_21 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1455 2503 (by decide +kernel)) (Block.ok.part holds15_21 0 2505 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_19 394 3565) (Block.part data15_20 0 1455))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 394 3565 (by decide +kernel)) (Block.ok.part holds15_20 0 1455 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 3174 785) (Block.add data15_18 (Block.part data15_19 0 394)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3174 785 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 394 (by decide +kernel))))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 2112 1846) (Block.part data15_17 0 3174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2112 1846 (by decide +kernel)) (Block.ok.part holds15_17 0 3174 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 1016 2943) (Block.part data15_16 0 2112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1016 2943 (by decide +kernel)) (Block.ok.part holds15_16 0 2112 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 3900 59) (Block.add data15_14 (Block.part data15_15 0 1016)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3900 59 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1016 (by decide +kernel))))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 2793 1165) (Block.part data15_13 0 3900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2793 1165 (by decide +kernel)) (Block.ok.part holds15_13 0 3900 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 1784 2175) (Block.part data15_12 0 2793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1784 2175 (by decide +kernel)) (Block.ok.part holds15_12 0 2793 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 663 3295) (Block.part data15_11 0 1784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 663 3295 (by decide +kernel)) (Block.ok.part holds15_11 0 1784 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3393 565) (Block.add data15_9 (Block.part data15_10 0 663)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3393 565 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 663 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2229 1730) (Block.part data15_8 0 3393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2229 1730 (by decide +kernel)) (Block.ok.part holds15_8 0 3393 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1102 2856) (Block.part data15_7 0 2229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1102 2856 (by decide +kernel)) (Block.ok.part holds15_7 0 2229 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 59 3900) (Block.part data15_6 0 1102))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 59 3900 (by decide +kernel)) (Block.ok.part holds15_6 0 1102 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3001 958) (Block.add data15_4 (Block.part data15_5 0 59)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3001 958 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 59 (by decide +kernel))))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2008 1950) (Block.part data15_3 0 3001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2008 1950 (by decide +kernel)) (Block.ok.part holds15_3 0 3001 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1007 2952) (Block.part data15_2 0 2008))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1007 2952 (by decide +kernel)) (Block.ok.part holds15_2 0 2008 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1007))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1007 (by decide +kernel)))

theorem holds13_27 : Block.ok 20 data13_27 :=
  Block.pass (b := (Block.add (Block.part data14_34 3033 954) data14_35)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_34 3033 954 (by decide +kernel)) holds14_35)
