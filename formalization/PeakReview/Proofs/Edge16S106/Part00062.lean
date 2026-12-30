module

public import PeakReview.Proofs.Edge16S106.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,998 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3620 392) (Block.part data22_1 0 3232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3620 392 (by decide +kernel)) (Block.ok.part holds22_1 0 3232 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3620 (by decide +kernel))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.part data21_61 404 3618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_61 404 3618 (by decide +kernel))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_60 627 3394) (Block.part data21_61 0 404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 627 3394 (by decide +kernel)) (Block.ok.part holds21_61 0 404 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_59 775 3246) (Block.part data21_60 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 775 3246 (by decide +kernel)) (Block.ok.part holds21_60 0 627 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_58 770 3251) (Block.part data21_59 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 770 3251 (by decide +kernel)) (Block.ok.part holds21_59 0 775 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_57 758 3263) (Block.part data21_58 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 758 3263 (by decide +kernel)) (Block.ok.part holds21_58 0 770 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_56 722 3300) (Block.part data21_57 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 722 3300 (by decide +kernel)) (Block.ok.part holds21_57 0 758 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_55 773 3248) (Block.part data21_56 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 773 3248 (by decide +kernel)) (Block.ok.part holds21_56 0 722 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_54 937 3084) (Block.part data21_55 0 773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 937 3084 (by decide +kernel)) (Block.ok.part holds21_55 0 773 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_53 1013 3008) (Block.part data21_54 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1013 3008 (by decide +kernel)) (Block.ok.part holds21_54 0 937 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_52 1021 3000) (Block.part data21_53 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1021 3000 (by decide +kernel)) (Block.ok.part holds21_53 0 1013 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_51 840 3182) (Block.part data21_52 0 1021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 840 3182 (by decide +kernel)) (Block.ok.part holds21_52 0 1021 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_50 637 3384) (Block.part data21_51 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 637 3384 (by decide +kernel)) (Block.ok.part holds21_51 0 840 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_49 317 3704) (Block.part data21_50 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 317 3704 (by decide +kernel)) (Block.ok.part holds21_50 0 637 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_47 3999 22) (Block.add data21_48 (Block.part data21_49 0 317)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3999 22 (by decide +kernel)) (Block.ok.add holds21_48 (Block.ok.part holds21_49 0 317 (by decide +kernel))))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_46 3605 417) (Block.part data21_47 0 3999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3605 417 (by decide +kernel)) (Block.ok.part holds21_47 0 3999 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_45 3259 762) (Block.part data21_46 0 3605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3259 762 (by decide +kernel)) (Block.ok.part holds21_46 0 3605 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_44 2929 1092) (Block.part data21_45 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 2929 1092 (by decide +kernel)) (Block.ok.part holds21_45 0 3259 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_43 2615 1406) (Block.part data21_44 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2615 1406 (by decide +kernel)) (Block.ok.part holds21_44 0 2929 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_42 2146 1875) (Block.part data21_43 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2146 1875 (by decide +kernel)) (Block.ok.part holds21_43 0 2615 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_41 2075 1947) (Block.part data21_42 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2075 1947 (by decide +kernel)) (Block.ok.part holds21_42 0 2146 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_40 1968 2053) (Block.part data21_41 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1968 2053 (by decide +kernel)) (Block.ok.part holds21_41 0 2075 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_39 1804 2217) (Block.part data21_40 0 1968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1804 2217 (by decide +kernel)) (Block.ok.part holds21_40 0 1968 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_38 1569 2452) (Block.part data21_39 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1569 2452 (by decide +kernel)) (Block.ok.part holds21_39 0 1804 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_37 1148 2873) (Block.part data21_38 0 1569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 1148 2873 (by decide +kernel)) (Block.ok.part holds21_38 0 1569 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_36 513 3509) (Block.part data21_37 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 513 3509 (by decide +kernel)) (Block.ok.part holds21_37 0 1148 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_34 3928 93) (Block.add data21_35 (Block.part data21_36 0 513)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3928 93 (by decide +kernel)) (Block.ok.add holds21_35 (Block.ok.part holds21_36 0 513 (by decide +kernel))))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_33 3350 671) (Block.part data21_34 0 3928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3350 671 (by decide +kernel)) (Block.ok.part holds21_34 0 3928 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_32 2886 1135) (Block.part data21_33 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2886 1135 (by decide +kernel)) (Block.ok.part holds21_33 0 3350 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_31 2559 1462) (Block.part data21_32 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2559 1462 (by decide +kernel)) (Block.ok.part holds21_32 0 2886 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_30 2051 1971) (Block.part data21_31 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2051 1971 (by decide +kernel)) (Block.ok.part holds21_31 0 2559 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_29 1558 2463) (Block.part data21_30 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1558 2463 (by decide +kernel)) (Block.ok.part holds21_30 0 2051 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_28 1186 2835) (Block.part data21_29 0 1558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1186 2835 (by decide +kernel)) (Block.ok.part holds21_29 0 1558 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_27 746 3275) (Block.part data21_28 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 746 3275 (by decide +kernel)) (Block.ok.part holds21_28 0 1186 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 256 3765) (Block.part data21_27 0 746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 256 3765 (by decide +kernel)) (Block.ok.part holds21_27 0 746 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_24 3974 47) (Block.add data21_25 (Block.part data21_26 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3974 47 (by decide +kernel)) (Block.ok.add holds21_25 (Block.ok.part holds21_26 0 256 (by decide +kernel))))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_23 3517 504) (Block.part data21_24 0 3974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3517 504 (by decide +kernel)) (Block.ok.part holds21_24 0 3974 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_22 3115 906) (Block.part data21_23 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3115 906 (by decide +kernel)) (Block.ok.part holds21_23 0 3517 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_21 2787 1234) (Block.part data21_22 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2787 1234 (by decide +kernel)) (Block.ok.part holds21_22 0 3115 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 2542 1480) (Block.part data21_21 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2542 1480 (by decide +kernel)) (Block.ok.part holds21_21 0 2787 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 2365 1656) (Block.part data21_20 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2365 1656 (by decide +kernel)) (Block.ok.part holds21_20 0 2542 (by decide +kernel)))
