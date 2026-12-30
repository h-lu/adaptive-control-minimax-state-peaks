module

public import PeakReview.Proofs.Press22.Part00038

/-! Terminal root 22. The kernel checks every transition on 146,620 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_14 : Block.ok 22 data34_14 :=
  Block.pass (b := (Block.add (Block.part data35_13 345 3741) (Block.part data35_14 0 562))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_13 345 3741 (by decide +kernel)) (Block.ok.part holds35_14 0 562 (by decide +kernel)))

theorem holds34_13 : Block.ok 22 data34_13 :=
  Block.pass (b := (Block.add (Block.part data35_12 361 3725) (Block.part data35_13 0 345))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_12 361 3725 (by decide +kernel)) (Block.ok.part holds35_13 0 345 (by decide +kernel)))

theorem holds34_12 : Block.ok 22 data34_12 :=
  Block.pass (b := (Block.add (Block.part data35_11 481 3605) (Block.part data35_12 0 361))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_11 481 3605 (by decide +kernel)) (Block.ok.part holds35_12 0 361 (by decide +kernel)))

theorem holds34_11 : Block.ok 22 data34_11 :=
  Block.pass (b := (Block.add (Block.part data35_10 561 3525) (Block.part data35_11 0 481))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_10 561 3525 (by decide +kernel)) (Block.ok.part holds35_11 0 481 (by decide +kernel)))

theorem holds34_10 : Block.ok 22 data34_10 :=
  Block.pass (b := (Block.add (Block.part data35_9 670 3417) (Block.part data35_10 0 561))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_9 670 3417 (by decide +kernel)) (Block.ok.part holds35_10 0 561 (by decide +kernel)))

theorem holds34_9 : Block.ok 22 data34_9 :=
  Block.pass (b := (Block.add (Block.part data35_8 943 3143) (Block.part data35_9 0 670))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_8 943 3143 (by decide +kernel)) (Block.ok.part holds35_9 0 670 (by decide +kernel)))

theorem holds34_8 : Block.ok 22 data34_8 :=
  Block.pass (b := (Block.add (Block.part data35_7 1322 2764) (Block.part data35_8 0 943))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_7 1322 2764 (by decide +kernel)) (Block.ok.part holds35_8 0 943 (by decide +kernel)))

theorem holds34_7 : Block.ok 22 data34_7 :=
  Block.pass (b := (Block.add (Block.part data35_6 1597 2489) (Block.part data35_7 0 1322))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_6 1597 2489 (by decide +kernel)) (Block.ok.part holds35_7 0 1322 (by decide +kernel)))

theorem holds34_6 : Block.ok 22 data34_6 :=
  Block.pass (b := (Block.add (Block.part data35_5 1775 2311) (Block.part data35_6 0 1597))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_5 1775 2311 (by decide +kernel)) (Block.ok.part holds35_6 0 1597 (by decide +kernel)))

theorem holds34_5 : Block.ok 22 data34_5 :=
  Block.pass (b := (Block.add (Block.part data35_4 2078 2009) (Block.part data35_5 0 1775))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_4 2078 2009 (by decide +kernel)) (Block.ok.part holds35_5 0 1775 (by decide +kernel)))

theorem holds34_4 : Block.ok 22 data34_4 :=
  Block.pass (b := (Block.add (Block.part data35_3 2372 1714) (Block.part data35_4 0 2078))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_3 2372 1714 (by decide +kernel)) (Block.ok.part holds35_4 0 2078 (by decide +kernel)))

theorem holds34_3 : Block.ok 22 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_2 2717 1369) (Block.part data35_3 0 2372))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_2 2717 1369 (by decide +kernel)) (Block.ok.part holds35_3 0 2372 (by decide +kernel)))

theorem holds34_2 : Block.ok 22 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_1 3041 1045) (Block.part data35_2 0 2717))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 3041 1045 (by decide +kernel)) (Block.ok.part holds35_2 0 2717 (by decide +kernel)))

theorem holds34_1 : Block.ok 22 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_0 3364 722) (Block.part data35_1 0 3041))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_0 3364 722 (by decide +kernel)) (Block.ok.part holds35_1 0 3041 (by decide +kernel)))

theorem holds34_0 : Block.ok 22 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 3364)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 3364 (by decide +kernel))

theorem holds33_62 : Block.ok 22 data33_62 :=
  Block.pass (b := (Block.part data34_62 586 3474)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_62 586 3474 (by decide +kernel))

theorem holds33_61 : Block.ok 22 data33_61 :=
  Block.pass (b := (Block.add (Block.part data34_61 850 3210) (Block.part data34_62 0 586))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_61 850 3210 (by decide +kernel)) (Block.ok.part holds34_62 0 586 (by decide +kernel)))

theorem holds33_60 : Block.ok 22 data33_60 :=
  Block.pass (b := (Block.add (Block.part data34_60 1053 3006) (Block.part data34_61 0 850))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_60 1053 3006 (by decide +kernel)) (Block.ok.part holds34_61 0 850 (by decide +kernel)))

theorem holds33_59 : Block.ok 22 data33_59 :=
  Block.pass (b := (Block.add (Block.part data34_59 1095 2965) (Block.part data34_60 0 1053))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_59 1095 2965 (by decide +kernel)) (Block.ok.part holds34_60 0 1053 (by decide +kernel)))

theorem holds33_58 : Block.ok 22 data33_58 :=
  Block.pass (b := (Block.add (Block.part data34_58 981 3078) (Block.part data34_59 0 1095))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_58 981 3078 (by decide +kernel)) (Block.ok.part holds34_59 0 1095 (by decide +kernel)))

theorem holds33_57 : Block.ok 22 data33_57 :=
  Block.pass (b := (Block.add (Block.part data34_57 964 3096) (Block.part data34_58 0 981))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_57 964 3096 (by decide +kernel)) (Block.ok.part holds34_58 0 981 (by decide +kernel)))

theorem holds33_56 : Block.ok 22 data33_56 :=
  Block.pass (b := (Block.add (Block.part data34_56 800 3259) (Block.part data34_57 0 964))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_56 800 3259 (by decide +kernel)) (Block.ok.part holds34_57 0 964 (by decide +kernel)))

theorem holds33_55 : Block.ok 22 data33_55 :=
  Block.pass (b := (Block.add (Block.part data34_55 634 3426) (Block.part data34_56 0 800))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_55 634 3426 (by decide +kernel)) (Block.ok.part holds34_56 0 800 (by decide +kernel)))

theorem holds33_54 : Block.ok 22 data33_54 :=
  Block.pass (b := (Block.add (Block.part data34_54 404 3655) (Block.part data34_55 0 634))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_54 404 3655 (by decide +kernel)) (Block.ok.part holds34_55 0 634 (by decide +kernel)))

theorem holds33_53 : Block.ok 22 data33_53 :=
  Block.pass (b := (Block.add (Block.part data34_53 74 3986) (Block.part data34_54 0 404))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_53 74 3986 (by decide +kernel)) (Block.ok.part holds34_54 0 404 (by decide +kernel)))

theorem holds33_52 : Block.ok 22 data33_52 :=
  Block.pass (b := (Block.add (Block.part data34_51 3941 118) (Block.add data34_52 (Block.part data34_53 0 74)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_51 3941 118 (by decide +kernel)) (Block.ok.add holds34_52 (Block.ok.part holds34_53 0 74 (by decide +kernel))))

theorem holds33_51 : Block.ok 22 data33_51 :=
  Block.pass (b := (Block.add (Block.part data34_50 3964 96) (Block.part data34_51 0 3941))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_50 3964 96 (by decide +kernel)) (Block.ok.part holds34_51 0 3941 (by decide +kernel)))

theorem holds33_50 : Block.ok 22 data33_50 :=
  Block.pass (b := (Block.part data34_50 231 3733)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_50 231 3733 (by decide +kernel))

theorem holds33_49 : Block.ok 22 data33_49 :=
  Block.pass (b := (Block.add (Block.part data34_49 1248 2811) (Block.part data34_50 0 231))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_49 1248 2811 (by decide +kernel)) (Block.ok.part holds34_50 0 231 (by decide +kernel)))

theorem holds33_48 : Block.ok 22 data33_48 :=
  Block.pass (b := (Block.add (Block.part data34_48 2009 2051) (Block.part data34_49 0 1248))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_48 2009 2051 (by decide +kernel)) (Block.ok.part holds34_49 0 1248 (by decide +kernel)))

theorem holds33_47 : Block.ok 22 data33_47 :=
  Block.pass (b := (Block.add (Block.part data34_47 2652 1407) (Block.part data34_48 0 2009))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_47 2652 1407 (by decide +kernel)) (Block.ok.part holds34_48 0 2009 (by decide +kernel)))

theorem holds33_46 : Block.ok 22 data33_46 :=
  Block.pass (b := (Block.add (Block.part data34_46 3070 990) (Block.part data34_47 0 2652))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_46 3070 990 (by decide +kernel)) (Block.ok.part holds34_47 0 2652 (by decide +kernel)))

theorem holds33_45 : Block.ok 22 data33_45 :=
  Block.pass (b := (Block.add (Block.part data34_45 3545 514) (Block.part data34_46 0 3070))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_45 3545 514 (by decide +kernel)) (Block.ok.part holds34_46 0 3070 (by decide +kernel)))

theorem holds33_44 : Block.ok 22 data33_44 :=
  Block.pass (b := (Block.add (Block.part data34_44 3930 130) (Block.part data34_45 0 3545))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_44 3930 130 (by decide +kernel)) (Block.ok.part holds34_45 0 3545 (by decide +kernel)))

theorem holds33_43 : Block.ok 22 data33_43 :=
  Block.pass (b := (Block.part data34_44 240 3690)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_44 240 3690 (by decide +kernel))

theorem holds33_42 : Block.ok 22 data33_42 :=
  Block.pass (b := (Block.add (Block.part data34_43 696 3364) (Block.part data34_44 0 240))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_43 696 3364 (by decide +kernel)) (Block.ok.part holds34_44 0 240 (by decide +kernel)))
