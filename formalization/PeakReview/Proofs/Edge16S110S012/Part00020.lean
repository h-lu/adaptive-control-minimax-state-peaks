module

public import PeakReview.Proofs.Edge16S110S012.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,685 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_33 43 3878) (Block.part data8_34 0 19))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 43 3878 (by decide +kernel)) (Block.ok.part holds8_34 0 19 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_32 195 3725) (Block.part data8_33 0 43))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 195 3725 (by decide +kernel)) (Block.ok.part holds8_33 0 43 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_31 350 3571) (Block.part data8_32 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_31 350 3571 (by decide +kernel)) (Block.ok.part holds8_32 0 195 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_30 481 3440) (Block.part data8_31 0 350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 481 3440 (by decide +kernel)) (Block.ok.part holds8_31 0 350 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_29 533 3387) (Block.part data8_30 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 533 3387 (by decide +kernel)) (Block.ok.part holds8_30 0 481 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_28 607 3314) (Block.part data8_29 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 607 3314 (by decide +kernel)) (Block.ok.part holds8_29 0 533 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_27 823 3098) (Block.part data8_28 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 823 3098 (by decide +kernel)) (Block.ok.part holds8_28 0 607 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_26 1018 2902) (Block.part data8_27 0 823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 1018 2902 (by decide +kernel)) (Block.ok.part holds8_27 0 823 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_25 1249 2672) (Block.part data8_26 0 1018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 1249 2672 (by decide +kernel)) (Block.ok.part holds8_26 0 1018 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_24 1436 2485) (Block.part data8_25 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 1436 2485 (by decide +kernel)) (Block.ok.part holds8_25 0 1249 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_23 1646 2274) (Block.part data8_24 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1646 2274 (by decide +kernel)) (Block.ok.part holds8_24 0 1436 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_22 1919 2002) (Block.part data8_23 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1919 2002 (by decide +kernel)) (Block.ok.part holds8_23 0 1646 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 2053 1868) (Block.part data8_22 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2053 1868 (by decide +kernel)) (Block.ok.part holds8_22 0 1919 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 2311 1609) (Block.part data8_21 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2311 1609 (by decide +kernel)) (Block.ok.part holds8_21 0 2053 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 2673 1248) (Block.part data8_20 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2673 1248 (by decide +kernel)) (Block.ok.part holds8_20 0 2311 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 2908 1013) (Block.part data8_19 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2908 1013 (by decide +kernel)) (Block.ok.part holds8_19 0 2673 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 3084 836) (Block.part data8_18 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 3084 836 (by decide +kernel)) (Block.ok.part holds8_18 0 2908 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 3300 621) (Block.part data8_17 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 3300 621 (by decide +kernel)) (Block.ok.part holds8_17 0 3084 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 3439 482) (Block.part data8_16 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 3439 482 (by decide +kernel)) (Block.ok.part holds8_16 0 3300 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 3808 112) (Block.part data8_15 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3808 112 (by decide +kernel)) (Block.ok.part holds8_15 0 3439 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_14 161 3647)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 161 3647 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 403 3518) (Block.part data8_14 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 403 3518 (by decide +kernel)) (Block.ok.part holds8_14 0 161 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 588 3333) (Block.part data8_13 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 588 3333 (by decide +kernel)) (Block.ok.part holds8_13 0 403 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 763 3157) (Block.part data8_12 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 763 3157 (by decide +kernel)) (Block.ok.part holds8_12 0 588 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 975 2946) (Block.part data8_11 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 975 2946 (by decide +kernel)) (Block.ok.part holds8_11 0 763 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 1066 2855) (Block.part data8_10 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1066 2855 (by decide +kernel)) (Block.ok.part holds8_10 0 975 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 1034 2886) (Block.part data8_9 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1034 2886 (by decide +kernel)) (Block.ok.part holds8_9 0 1066 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 1042 2879) (Block.part data8_8 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1042 2879 (by decide +kernel)) (Block.ok.part holds8_8 0 1034 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 941 2980) (Block.part data8_7 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 941 2980 (by decide +kernel)) (Block.ok.part holds8_7 0 1042 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 1016 2904) (Block.part data8_6 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1016 2904 (by decide +kernel)) (Block.ok.part holds8_6 0 941 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 953 2968) (Block.part data8_5 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 953 2968 (by decide +kernel)) (Block.ok.part holds8_5 0 1016 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 887 3034) (Block.part data8_4 0 953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 887 3034 (by decide +kernel)) (Block.ok.part holds8_4 0 953 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 623 3297) (Block.part data8_3 0 887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 623 3297 (by decide +kernel)) (Block.ok.part holds8_3 0 887 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 285 3636) (Block.part data8_2 0 623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 285 3636 (by decide +kernel)) (Block.ok.part holds8_2 0 623 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 285 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_34 3099 858) data7_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 3099 858 (by decide +kernel)) holds7_35)

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_33 2264 1693) (Block.part data7_34 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 2264 1693 (by decide +kernel)) (Block.ok.part holds7_34 0 3099 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_32 1621 2336) (Block.part data7_33 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 1621 2336 (by decide +kernel)) (Block.ok.part holds7_33 0 2264 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_31 1066 2891) (Block.part data7_32 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 1066 2891 (by decide +kernel)) (Block.ok.part holds7_32 0 1621 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_30 389 3567) (Block.part data7_31 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 389 3567 (by decide +kernel)) (Block.ok.part holds7_31 0 1066 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_28 3661 296) (Block.add data7_29 (Block.part data7_30 0 389)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3661 296 (by decide +kernel)) (Block.ok.add holds7_29 (Block.ok.part holds7_30 0 389 (by decide +kernel))))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_27 3060 897) (Block.part data7_28 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 3060 897 (by decide +kernel)) (Block.ok.part holds7_28 0 3661 (by decide +kernel)))
