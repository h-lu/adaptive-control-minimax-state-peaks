module

public import PeakReview.Proofs.Edge16S101.Part00065

/-! Terminal root 16. The kernel checks every transition on 167,743 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 2782 1225) (Block.add data17_17 (Block.part data17_18 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2782 1225 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 420 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_15 1227 2781) (Block.part data17_16 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1227 2781 (by decide +kernel)) (Block.ok.part holds17_16 0 2782 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 3719 288) (Block.add data17_14 (Block.part data17_15 0 1227)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3719 288 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 1227 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_12 2115 1892) (Block.part data17_13 0 3719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2115 1892 (by decide +kernel)) (Block.ok.part holds17_13 0 3719 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_11 590 3417) (Block.part data17_12 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 590 3417 (by decide +kernel)) (Block.ok.part holds17_12 0 2115 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 3086 921) (Block.add data17_10 (Block.part data17_11 0 590)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3086 921 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 590 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 1618 2389) (Block.part data17_9 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1618 2389 (by decide +kernel)) (Block.ok.part holds17_9 0 3086 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_7 18 3989) (Block.part data17_8 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 18 3989 (by decide +kernel)) (Block.ok.part holds17_8 0 1618 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 2469 1539) (Block.add data17_6 (Block.part data17_7 0 18)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2469 1539 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 18 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 824 3183) (Block.part data17_5 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 824 3183 (by decide +kernel)) (Block.ok.part holds17_5 0 2469 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 3200 807) (Block.add data17_3 (Block.part data17_4 0 824)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3200 807 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 824 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1656 2351) (Block.part data17_2 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1656 2351 (by decide +kernel)) (Block.ok.part holds17_2 0 3200 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1656 (by decide +kernel)))

theorem holds15_39 : Block.ok 16 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_57 2440 1575) data16_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_57 2440 1575 (by decide +kernel)) holds16_58)

theorem holds15_38 : Block.ok 16 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_56 862 3153) (Block.part data16_57 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_56 862 3153 (by decide +kernel)) (Block.ok.part holds16_57 0 2440 (by decide +kernel)))

theorem holds15_37 : Block.ok 16 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_54 3267 748) (Block.add data16_55 (Block.part data16_56 0 862)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_54 3267 748 (by decide +kernel)) (Block.ok.add holds16_55 (Block.ok.part holds16_56 0 862 (by decide +kernel))))

theorem holds15_36 : Block.ok 16 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_53 1485 2530) (Block.part data16_54 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_53 1485 2530 (by decide +kernel)) (Block.ok.part holds16_54 0 3267 (by decide +kernel)))

theorem holds15_35 : Block.ok 16 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_51 3731 284) (Block.add data16_52 (Block.part data16_53 0 1485)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 3731 284 (by decide +kernel)) (Block.ok.add holds16_52 (Block.ok.part holds16_53 0 1485 (by decide +kernel))))

theorem holds15_34 : Block.ok 16 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_50 1768 2247) (Block.part data16_51 0 3731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_50 1768 2247 (by decide +kernel)) (Block.ok.part holds16_51 0 3731 (by decide +kernel)))

theorem holds15_33 : Block.ok 16 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_48 3828 187) (Block.add data16_49 (Block.part data16_50 0 1768)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 3828 187 (by decide +kernel)) (Block.ok.add holds16_49 (Block.ok.part holds16_50 0 1768 (by decide +kernel))))

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_47 1852 2163) (Block.part data16_48 0 3828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 1852 2163 (by decide +kernel)) (Block.ok.part holds16_48 0 3828 (by decide +kernel)))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_45 3936 80) (Block.add data16_46 (Block.part data16_47 0 1852)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 3936 80 (by decide +kernel)) (Block.ok.add holds16_46 (Block.ok.part holds16_47 0 1852 (by decide +kernel))))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_44 1966 2049) (Block.part data16_45 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 1966 2049 (by decide +kernel)) (Block.ok.part holds16_45 0 3936 (by decide +kernel)))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_43 115 3900) (Block.part data16_44 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 115 3900 (by decide +kernel)) (Block.ok.part holds16_44 0 1966 (by decide +kernel)))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_41 2111 1904) (Block.add data16_42 (Block.part data16_43 0 115)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2111 1904 (by decide +kernel)) (Block.ok.add holds16_42 (Block.ok.part holds16_43 0 115 (by decide +kernel))))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_40 138 3877) (Block.part data16_41 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 138 3877 (by decide +kernel)) (Block.ok.part holds16_41 0 2111 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_38 2196 1819) (Block.add data16_39 (Block.part data16_40 0 138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2196 1819 (by decide +kernel)) (Block.ok.add holds16_39 (Block.ok.part holds16_40 0 138 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_37 237 3778) (Block.part data16_38 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 237 3778 (by decide +kernel)) (Block.ok.part holds16_38 0 2196 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_35 2329 1686) (Block.add data16_36 (Block.part data16_37 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 2329 1686 (by decide +kernel)) (Block.ok.add holds16_36 (Block.ok.part holds16_37 0 237 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_34 361 3654) (Block.part data16_35 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 361 3654 (by decide +kernel)) (Block.ok.part holds16_35 0 2329 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_32 2293 1723) (Block.add data16_33 (Block.part data16_34 0 361)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 2293 1723 (by decide +kernel)) (Block.ok.add holds16_33 (Block.ok.part holds16_34 0 361 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_31 262 3753) (Block.part data16_32 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 262 3753 (by decide +kernel)) (Block.ok.part holds16_32 0 2293 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 2322 1693) (Block.add data16_30 (Block.part data16_31 0 262)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 2322 1693 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 262 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_28 357 3658) (Block.part data16_29 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 357 3658 (by decide +kernel)) (Block.ok.part holds16_29 0 2322 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 2361 1655) (Block.add data16_27 (Block.part data16_28 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2361 1655 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 357 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_25 348 3667) (Block.part data16_26 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 348 3667 (by decide +kernel)) (Block.ok.part holds16_26 0 2361 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 2391 1624) (Block.add data16_24 (Block.part data16_25 0 348)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2391 1624 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 348 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_22 414 3601) (Block.part data16_23 0 2391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 414 3601 (by decide +kernel)) (Block.ok.part holds16_23 0 2391 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 2441 1574) (Block.add data16_21 (Block.part data16_22 0 414)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2441 1574 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 414 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_19 463 3553) (Block.part data16_20 0 2441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 463 3553 (by decide +kernel)) (Block.ok.part holds16_20 0 2441 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 2571 1444) (Block.add data16_18 (Block.part data16_19 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2571 1444 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 463 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_16 634 3381) (Block.part data16_17 0 2571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 634 3381 (by decide +kernel)) (Block.ok.part holds16_17 0 2571 (by decide +kernel)))
