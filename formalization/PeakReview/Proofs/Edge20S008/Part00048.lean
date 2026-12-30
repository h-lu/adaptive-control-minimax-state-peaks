module

public import PeakReview.Proofs.Edge20S008.Part00041

/-! Terminal root 20. The kernel checks every transition on 168,141 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_21 2960 1064) (Block.part data17_22 0 3346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2960 1064 (by decide +kernel)) (Block.ok.part holds17_22 0 3346 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_20 2638 1385) (Block.part data17_21 0 2960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2638 1385 (by decide +kernel)) (Block.ok.part holds17_21 0 2960 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 2432 1592) (Block.part data17_20 0 2638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2432 1592 (by decide +kernel)) (Block.ok.part holds17_20 0 2638 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 2252 1772) (Block.part data17_19 0 2432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2252 1772 (by decide +kernel)) (Block.ok.part holds17_19 0 2432 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 1989 2034) (Block.part data17_18 0 2252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1989 2034 (by decide +kernel)) (Block.ok.part holds17_18 0 2252 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 1801 2223) (Block.part data17_17 0 1989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1801 2223 (by decide +kernel)) (Block.ok.part holds17_17 0 1989 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 1572 2452) (Block.part data17_16 0 1801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1572 2452 (by decide +kernel)) (Block.ok.part holds17_16 0 1801 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 1179 2844) (Block.part data17_15 0 1572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1179 2844 (by decide +kernel)) (Block.ok.part holds17_15 0 1572 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 1035 2989) (Block.part data17_14 0 1179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1035 2989 (by decide +kernel)) (Block.ok.part holds17_14 0 1179 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 863 3161) (Block.part data17_13 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 863 3161 (by decide +kernel)) (Block.ok.part holds17_13 0 1035 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 923 3100) (Block.part data17_12 0 863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 923 3100 (by decide +kernel)) (Block.ok.part holds17_12 0 863 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 1011 3013) (Block.part data17_11 0 923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1011 3013 (by decide +kernel)) (Block.ok.part holds17_11 0 923 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 1067 2957) (Block.part data17_10 0 1011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1067 2957 (by decide +kernel)) (Block.ok.part holds17_10 0 1011 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 996 3027) (Block.part data17_9 0 1067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 996 3027 (by decide +kernel)) (Block.ok.part holds17_9 0 1067 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 981 3043) (Block.part data17_8 0 996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 981 3043 (by decide +kernel)) (Block.ok.part holds17_8 0 996 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 916 3108) (Block.part data17_7 0 981))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 916 3108 (by decide +kernel)) (Block.ok.part holds17_7 0 981 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 726 3297) (Block.part data17_6 0 916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 726 3297 (by decide +kernel)) (Block.ok.part holds17_6 0 916 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 580 3444) (Block.part data17_5 0 726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 580 3444 (by decide +kernel)) (Block.ok.part holds17_5 0 726 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 471 3553) (Block.part data17_4 0 580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 471 3553 (by decide +kernel)) (Block.ok.part holds17_4 0 580 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 412 3611) (Block.part data17_3 0 471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 412 3611 (by decide +kernel)) (Block.ok.part holds17_3 0 471 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 272 3752) (Block.part data17_2 0 412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 272 3752 (by decide +kernel)) (Block.ok.part holds17_2 0 412 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 272 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_41 2798 1199) data16_42)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2798 1199 (by decide +kernel)) holds16_42)

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_40 1589 2407) (Block.part data16_41 0 2798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1589 2407 (by decide +kernel)) (Block.ok.part holds16_41 0 2798 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_39 581 3416) (Block.part data16_40 0 1589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 581 3416 (by decide +kernel)) (Block.ok.part holds16_40 0 1589 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_37 3520 477) (Block.add data16_38 (Block.part data16_39 0 581)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 3520 477 (by decide +kernel)) (Block.ok.add holds16_38 (Block.ok.part holds16_39 0 581 (by decide +kernel))))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_36 2676 1320) (Block.part data16_37 0 3520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 2676 1320 (by decide +kernel)) (Block.ok.part holds16_37 0 3520 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_35 1706 2291) (Block.part data16_36 0 2676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 1706 2291 (by decide +kernel)) (Block.ok.part holds16_36 0 2676 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_34 842 3154) (Block.part data16_35 0 1706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 842 3154 (by decide +kernel)) (Block.ok.part holds16_35 0 1706 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_33 17 3980) (Block.part data16_34 0 842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 17 3980 (by decide +kernel)) (Block.ok.part holds16_34 0 842 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_31 3222 775) (Block.add data16_32 (Block.part data16_33 0 17)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 3222 775 (by decide +kernel)) (Block.ok.add holds16_32 (Block.ok.part holds16_33 0 17 (by decide +kernel))))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_30 2383 1613) (Block.part data16_31 0 3222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2383 1613 (by decide +kernel)) (Block.ok.part holds16_31 0 3222 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_29 1552 2445) (Block.part data16_30 0 2383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1552 2445 (by decide +kernel)) (Block.ok.part holds16_30 0 2383 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_28 692 3305) (Block.part data16_29 0 1552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 692 3305 (by decide +kernel)) (Block.ok.part holds16_29 0 1552 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_26 3883 114) (Block.add data16_27 (Block.part data16_28 0 692)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 3883 114 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 692 (by decide +kernel))))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_25 2926 1070) (Block.part data16_26 0 3883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2926 1070 (by decide +kernel)) (Block.ok.part holds16_26 0 3883 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_24 2180 1817) (Block.part data16_25 0 2926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2180 1817 (by decide +kernel)) (Block.ok.part holds16_25 0 2926 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_23 1375 2621) (Block.part data16_24 0 2180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1375 2621 (by decide +kernel)) (Block.ok.part holds16_24 0 2180 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_22 582 3415) (Block.part data16_23 0 1375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 582 3415 (by decide +kernel)) (Block.ok.part holds16_23 0 1375 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 3702 295) (Block.add data16_21 (Block.part data16_22 0 582)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3702 295 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 582 (by decide +kernel))))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 2971 1025) (Block.part data16_20 0 3702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2971 1025 (by decide +kernel)) (Block.ok.part holds16_20 0 3702 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 2301 1696) (Block.part data16_19 0 2971))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2301 1696 (by decide +kernel)) (Block.ok.part holds16_19 0 2971 (by decide +kernel)))
