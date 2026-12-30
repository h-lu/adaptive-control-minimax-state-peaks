module

public import PeakReview.Proofs.Edge16S092.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,102 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_37 3804 164) (Block.part data22_38 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3804 164 (by decide +kernel)) (Block.ok.part holds22_38 0 3750 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_36 3771 196) (Block.part data22_37 0 3804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3771 196 (by decide +kernel)) (Block.ok.part holds22_37 0 3804 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_35 3566 401) (Block.part data22_36 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3566 401 (by decide +kernel)) (Block.ok.part holds22_36 0 3771 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_34 3386 582) (Block.part data22_35 0 3566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3386 582 (by decide +kernel)) (Block.ok.part holds22_35 0 3566 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_33 3390 577) (Block.part data22_34 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3390 577 (by decide +kernel)) (Block.ok.part holds22_34 0 3386 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_32 3651 316) (Block.part data22_33 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3651 316 (by decide +kernel)) (Block.ok.part holds22_33 0 3390 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_31 3847 121) (Block.part data22_32 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3847 121 (by decide +kernel)) (Block.ok.part holds22_32 0 3651 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_30 3902 65) (Block.part data22_31 0 3847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3902 65 (by decide +kernel)) (Block.ok.part holds22_31 0 3847 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_29 3856 111) (Block.part data22_30 0 3902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3856 111 (by decide +kernel)) (Block.ok.part holds22_30 0 3902 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_28 3863 105) (Block.part data22_29 0 3856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 3863 105 (by decide +kernel)) (Block.ok.part holds22_29 0 3856 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.part data22_28 9 3854)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_28 9 3854 (by decide +kernel))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 240 3727) (Block.part data22_28 0 9))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 240 3727 (by decide +kernel)) (Block.ok.part holds22_28 0 9 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 509 3458) (Block.part data22_27 0 240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 509 3458 (by decide +kernel)) (Block.ok.part holds22_27 0 240 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_25 681 3287) (Block.part data22_26 0 509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 681 3287 (by decide +kernel)) (Block.ok.part holds22_26 0 509 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_24 820 3147) (Block.part data22_25 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 820 3147 (by decide +kernel)) (Block.ok.part holds22_25 0 681 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_23 1123 2845) (Block.part data22_24 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 1123 2845 (by decide +kernel)) (Block.ok.part holds22_24 0 820 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 1468 2499) (Block.part data22_23 0 1123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1468 2499 (by decide +kernel)) (Block.ok.part holds22_23 0 1123 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 1745 2222) (Block.part data22_22 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1745 2222 (by decide +kernel)) (Block.ok.part holds22_22 0 1468 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 1949 2019) (Block.part data22_21 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1949 2019 (by decide +kernel)) (Block.ok.part holds22_21 0 1745 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 1930 2037) (Block.part data22_20 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 1930 2037 (by decide +kernel)) (Block.ok.part holds22_20 0 1949 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 2236 1731) (Block.part data22_19 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2236 1731 (by decide +kernel)) (Block.ok.part holds22_19 0 1930 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_17 2718 1250) (Block.part data22_18 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2718 1250 (by decide +kernel)) (Block.ok.part holds22_18 0 2236 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_16 3317 650) (Block.part data22_17 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3317 650 (by decide +kernel)) (Block.ok.part holds22_17 0 2718 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.part data22_16 17 3300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_16 17 3300 (by decide +kernel))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 740 3227) (Block.part data22_16 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 740 3227 (by decide +kernel)) (Block.ok.part holds22_16 0 17 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 1469 2499) (Block.part data22_15 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1469 2499 (by decide +kernel)) (Block.ok.part holds22_15 0 740 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 2257 1710) (Block.part data22_14 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2257 1710 (by decide +kernel)) (Block.ok.part holds22_14 0 1469 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 2971 996) (Block.part data22_13 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2971 996 (by decide +kernel)) (Block.ok.part holds22_13 0 2257 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 3652 316) (Block.part data22_12 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3652 316 (by decide +kernel)) (Block.ok.part holds22_12 0 2971 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.part data22_11 367 3285)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 367 3285 (by decide +kernel))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1051 2916) (Block.part data22_11 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1051 2916 (by decide +kernel)) (Block.ok.part holds22_11 0 367 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1759 2208) (Block.part data22_10 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1759 2208 (by decide +kernel)) (Block.ok.part holds22_10 0 1051 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 2623 1345) (Block.part data22_9 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2623 1345 (by decide +kernel)) (Block.ok.part holds22_9 0 1759 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 3717 250) (Block.part data22_8 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3717 250 (by decide +kernel)) (Block.ok.part holds22_8 0 2623 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.part data22_7 1044 2673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 1044 2673 (by decide +kernel))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2112 1855) (Block.part data22_7 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2112 1855 (by decide +kernel)) (Block.ok.part holds22_7 0 1044 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 2895 1073) (Block.part data22_6 0 2112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2895 1073 (by decide +kernel)) (Block.ok.part holds22_6 0 2112 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 3820 147) (Block.part data22_5 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3820 147 (by decide +kernel)) (Block.ok.part holds22_5 0 2895 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_4 570 3250)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 570 3250 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1627 2340) (Block.part data22_4 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1627 2340 (by decide +kernel)) (Block.ok.part holds22_4 0 570 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2509 1459) (Block.part data22_3 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2509 1459 (by decide +kernel)) (Block.ok.part holds22_3 0 1627 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2978 989) (Block.part data22_2 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2978 989 (by decide +kernel)) (Block.ok.part holds22_2 0 2509 (by decide +kernel)))
