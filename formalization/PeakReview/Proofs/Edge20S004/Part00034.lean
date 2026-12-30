module

public import PeakReview.Proofs.Edge20S004.Part00027

/-! Terminal root 20. The kernel checks every transition on 166,427 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_29 3593 366) data18_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3593 366 (by decide +kernel)) holds18_30)

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_28 3112 846) (Block.part data18_29 0 3593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3112 846 (by decide +kernel)) (Block.ok.part holds18_29 0 3593 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 2604 1355) (Block.part data18_28 0 3112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2604 1355 (by decide +kernel)) (Block.ok.part holds18_28 0 3112 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 2127 1832) (Block.part data18_27 0 2604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2127 1832 (by decide +kernel)) (Block.ok.part holds18_27 0 2604 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 1637 2321) (Block.part data18_26 0 2127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1637 2321 (by decide +kernel)) (Block.ok.part holds18_26 0 2127 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 1315 2644) (Block.part data18_25 0 1637))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1315 2644 (by decide +kernel)) (Block.ok.part holds18_25 0 1637 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 1029 2930) (Block.part data18_24 0 1315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1029 2930 (by decide +kernel)) (Block.ok.part holds18_24 0 1315 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 887 3071) (Block.part data18_23 0 1029))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 887 3071 (by decide +kernel)) (Block.ok.part holds18_23 0 1029 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 821 3138) (Block.part data18_22 0 887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 821 3138 (by decide +kernel)) (Block.ok.part holds18_22 0 887 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 681 3278) (Block.part data18_21 0 821))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 681 3278 (by decide +kernel)) (Block.ok.part holds18_21 0 821 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 553 3405) (Block.part data18_20 0 681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 553 3405 (by decide +kernel)) (Block.ok.part holds18_20 0 681 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 606 3353) (Block.part data18_19 0 553))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 606 3353 (by decide +kernel)) (Block.ok.part holds18_19 0 553 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 751 3208) (Block.part data18_18 0 606))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 751 3208 (by decide +kernel)) (Block.ok.part holds18_18 0 606 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 924 3034) (Block.part data18_17 0 751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 924 3034 (by decide +kernel)) (Block.ok.part holds18_17 0 751 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 1314 2645) (Block.part data18_16 0 924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1314 2645 (by decide +kernel)) (Block.ok.part holds18_16 0 924 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 1896 2062) (Block.part data18_15 0 1314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1896 2062 (by decide +kernel)) (Block.ok.part holds18_15 0 1314 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 2595 1364) (Block.part data18_14 0 1896))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2595 1364 (by decide +kernel)) (Block.ok.part holds18_14 0 1896 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 3166 793) (Block.part data18_13 0 2595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3166 793 (by decide +kernel)) (Block.ok.part holds18_13 0 2595 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 3734 224) (Block.part data18_12 0 3166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3734 224 (by decide +kernel)) (Block.ok.part holds18_12 0 3166 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.part data18_11 102 3632)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_11 102 3632 (by decide +kernel))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 418 3541) (Block.part data18_11 0 102))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 418 3541 (by decide +kernel)) (Block.ok.part holds18_11 0 102 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 638 3321) (Block.part data18_10 0 418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 638 3321 (by decide +kernel)) (Block.ok.part holds18_10 0 418 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 748 3210) (Block.part data18_9 0 638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 748 3210 (by decide +kernel)) (Block.ok.part holds18_9 0 638 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 905 3054) (Block.part data18_8 0 748))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 905 3054 (by decide +kernel)) (Block.ok.part holds18_8 0 748 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 1179 2780) (Block.part data18_7 0 905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1179 2780 (by decide +kernel)) (Block.ok.part holds18_7 0 905 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 1495 2463) (Block.part data18_6 0 1179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1495 2463 (by decide +kernel)) (Block.ok.part holds18_6 0 1179 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1697 2262) (Block.part data18_5 0 1495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1697 2262 (by decide +kernel)) (Block.ok.part holds18_5 0 1495 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2034 1925) (Block.part data18_4 0 1697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2034 1925 (by decide +kernel)) (Block.ok.part holds18_4 0 1697 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2470 1488) (Block.part data18_3 0 2034))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2470 1488 (by decide +kernel)) (Block.ok.part holds18_3 0 2034 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2978 981) (Block.part data18_2 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2978 981 (by decide +kernel)) (Block.ok.part holds18_2 0 2470 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3471 487) (Block.part data18_1 0 2978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3471 487 (by decide +kernel)) (Block.ok.part holds18_1 0 2978 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3471)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3471 (by decide +kernel))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_30 3371 609) data17_31)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3371 609 (by decide +kernel)) holds17_31)

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_29 2722 1259) (Block.part data17_30 0 3371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2722 1259 (by decide +kernel)) (Block.ok.part holds17_30 0 3371 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_28 2125 1855) (Block.part data17_29 0 2722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2125 1855 (by decide +kernel)) (Block.ok.part holds17_29 0 2722 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_27 1574 2406) (Block.part data17_28 0 2125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1574 2406 (by decide +kernel)) (Block.ok.part holds17_28 0 2125 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_26 1058 2923) (Block.part data17_27 0 1574))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1058 2923 (by decide +kernel)) (Block.ok.part holds17_27 0 1574 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_25 720 3260) (Block.part data17_26 0 1058))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 720 3260 (by decide +kernel)) (Block.ok.part holds17_26 0 1058 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_24 458 3522) (Block.part data17_25 0 720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 458 3522 (by decide +kernel)) (Block.ok.part holds17_25 0 720 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_23 253 3728) (Block.part data17_24 0 458))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 253 3728 (by decide +kernel)) (Block.ok.part holds17_24 0 458 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_22 28 3952) (Block.part data17_23 0 253))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 28 3952 (by decide +kernel)) (Block.ok.part holds17_23 0 253 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_20 3882 98) (Block.add data17_21 (Block.part data17_22 0 28)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3882 98 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 28 (by decide +kernel))))
