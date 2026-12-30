module

public import PeakReview.Proofs.Edge16S104S012.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,265 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2548 1418) (Block.part data9_1 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2548 1418 (by decide +kernel)) (Block.ok.part holds9_1 0 1340 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2548)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2548 (by decide +kernel))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.part data8_31 392 3530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_31 392 3530 (by decide +kernel))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_30 1036 2886) (Block.part data8_31 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 1036 2886 (by decide +kernel)) (Block.ok.part holds8_31 0 392 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_29 1553 2368) (Block.part data8_30 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 1553 2368 (by decide +kernel)) (Block.ok.part holds8_30 0 1036 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_28 1909 2013) (Block.part data8_29 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 1909 2013 (by decide +kernel)) (Block.ok.part holds8_29 0 1553 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_27 2229 1692) (Block.part data8_28 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 2229 1692 (by decide +kernel)) (Block.ok.part holds8_28 0 1909 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_26 2487 1435) (Block.part data8_27 0 2229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 2487 1435 (by decide +kernel)) (Block.ok.part holds8_27 0 2229 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_25 2752 1170) (Block.part data8_26 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 2752 1170 (by decide +kernel)) (Block.ok.part holds8_26 0 2487 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 2977 944) (Block.part data8_25 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 2977 944 (by decide +kernel)) (Block.ok.part holds8_25 0 2752 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 3195 727) (Block.part data8_24 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 3195 727 (by decide +kernel)) (Block.ok.part holds8_24 0 2977 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 3362 559) (Block.part data8_23 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 3362 559 (by decide +kernel)) (Block.ok.part holds8_23 0 3195 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 3508 414) (Block.part data8_22 0 3362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 3508 414 (by decide +kernel)) (Block.ok.part holds8_22 0 3362 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 3613 309) (Block.part data8_21 0 3508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 3613 309 (by decide +kernel)) (Block.ok.part holds8_21 0 3508 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 3731 190) (Block.part data8_20 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3731 190 (by decide +kernel)) (Block.ok.part holds8_20 0 3613 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_19 46 3685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_19 46 3685 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 200 3722) (Block.part data8_19 0 46))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 200 3722 (by decide +kernel)) (Block.ok.part holds8_19 0 46 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 354 3567) (Block.part data8_18 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 354 3567 (by decide +kernel)) (Block.ok.part holds8_18 0 200 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 587 3335) (Block.part data8_17 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 587 3335 (by decide +kernel)) (Block.ok.part holds8_17 0 354 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 685 3237) (Block.part data8_16 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 685 3237 (by decide +kernel)) (Block.ok.part holds8_16 0 587 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 822 3099) (Block.part data8_15 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 822 3099 (by decide +kernel)) (Block.ok.part holds8_15 0 685 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_13 1155 2767) (Block.part data8_14 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1155 2767 (by decide +kernel)) (Block.ok.part holds8_14 0 822 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_12 1364 2557) (Block.part data8_13 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1364 2557 (by decide +kernel)) (Block.ok.part holds8_13 0 1155 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_11 1578 2344) (Block.part data8_12 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1578 2344 (by decide +kernel)) (Block.ok.part holds8_12 0 1364 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 1813 2109) (Block.part data8_11 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1813 2109 (by decide +kernel)) (Block.ok.part holds8_11 0 1578 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 2021 1900) (Block.part data8_10 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2021 1900 (by decide +kernel)) (Block.ok.part holds8_10 0 1813 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 2088 1834) (Block.part data8_9 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2088 1834 (by decide +kernel)) (Block.ok.part holds8_9 0 2021 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 2113 1808) (Block.part data8_8 0 2088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2113 1808 (by decide +kernel)) (Block.ok.part holds8_8 0 2088 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 2296 1626) (Block.part data8_7 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2296 1626 (by decide +kernel)) (Block.ok.part holds8_7 0 2113 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2419 1503) (Block.part data8_6 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2419 1503 (by decide +kernel)) (Block.ok.part holds8_6 0 2296 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2559 1362) (Block.part data8_5 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2559 1362 (by decide +kernel)) (Block.ok.part holds8_5 0 2419 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2780 1142) (Block.part data8_4 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2780 1142 (by decide +kernel)) (Block.ok.part holds8_4 0 2559 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2964 957) (Block.part data8_3 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2964 957 (by decide +kernel)) (Block.ok.part holds8_3 0 2780 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3200 722) (Block.part data8_2 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3200 722 (by decide +kernel)) (Block.ok.part holds8_2 0 2964 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3537 384) (Block.part data8_1 0 3200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3537 384 (by decide +kernel)) (Block.ok.part holds8_1 0 3200 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3537 (by decide +kernel))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_32 3855 160) data7_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 3855 160 (by decide +kernel)) holds7_33)

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_31 3691 324) (Block.part data7_32 0 3855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 3691 324 (by decide +kernel)) (Block.ok.part holds7_32 0 3855 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_30 3552 464) (Block.part data7_31 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 3552 464 (by decide +kernel)) (Block.ok.part holds7_31 0 3691 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_29 3335 680) (Block.part data7_30 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 3335 680 (by decide +kernel)) (Block.ok.part holds7_30 0 3552 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 3041 974) (Block.part data7_29 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3041 974 (by decide +kernel)) (Block.ok.part holds7_29 0 3335 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 2787 1229) (Block.part data7_28 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2787 1229 (by decide +kernel)) (Block.ok.part holds7_28 0 3041 (by decide +kernel)))
