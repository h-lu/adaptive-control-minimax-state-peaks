module

public import PeakReview.Proofs.Edge16S084.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,542 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_54 923 3091) (Block.part data21_55 0 1211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 923 3091 (by decide +kernel)) (Block.ok.part holds21_55 0 1211 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_53 579 3435) (Block.part data21_54 0 923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 579 3435 (by decide +kernel)) (Block.ok.part holds21_54 0 923 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_52 145 3869) (Block.part data21_53 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 145 3869 (by decide +kernel)) (Block.ok.part holds21_53 0 579 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_50 3662 352) (Block.add data21_51 (Block.part data21_52 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 3662 352 (by decide +kernel)) (Block.ok.add holds21_51 (Block.ok.part holds21_52 0 145 (by decide +kernel))))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_49 3444 570) (Block.part data21_50 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3444 570 (by decide +kernel)) (Block.ok.part holds21_50 0 3662 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_48 3146 868) (Block.part data21_49 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3146 868 (by decide +kernel)) (Block.ok.part holds21_49 0 3444 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_47 2972 1042) (Block.part data21_48 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2972 1042 (by decide +kernel)) (Block.ok.part holds21_48 0 3146 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_46 2664 1350) (Block.part data21_47 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 2664 1350 (by decide +kernel)) (Block.ok.part holds21_47 0 2972 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_45 2518 1496) (Block.part data21_46 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 2518 1496 (by decide +kernel)) (Block.ok.part holds21_46 0 2664 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_44 2264 1750) (Block.part data21_45 0 2518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 2264 1750 (by decide +kernel)) (Block.ok.part holds21_45 0 2518 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_43 2173 1841) (Block.part data21_44 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2173 1841 (by decide +kernel)) (Block.ok.part holds21_44 0 2264 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_42 1882 2132) (Block.part data21_43 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1882 2132 (by decide +kernel)) (Block.ok.part holds21_43 0 2173 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_41 1644 2370) (Block.part data21_42 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 1644 2370 (by decide +kernel)) (Block.ok.part holds21_42 0 1882 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_40 1424 2590) (Block.part data21_41 0 1644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1424 2590 (by decide +kernel)) (Block.ok.part holds21_41 0 1644 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_39 1166 2848) (Block.part data21_40 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1166 2848 (by decide +kernel)) (Block.ok.part holds21_40 0 1424 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_38 1083 2931) (Block.part data21_39 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1083 2931 (by decide +kernel)) (Block.ok.part holds21_39 0 1166 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_37 854 3160) (Block.part data21_38 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 854 3160 (by decide +kernel)) (Block.ok.part holds21_38 0 1083 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_36 746 3268) (Block.part data21_37 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 746 3268 (by decide +kernel)) (Block.ok.part holds21_37 0 854 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_35 702 3312) (Block.part data21_36 0 746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 702 3312 (by decide +kernel)) (Block.ok.part holds21_36 0 746 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 759 3255) (Block.part data21_35 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 759 3255 (by decide +kernel)) (Block.ok.part holds21_35 0 702 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 1047 2967) (Block.part data21_34 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1047 2967 (by decide +kernel)) (Block.ok.part holds21_34 0 759 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 1092 2922) (Block.part data21_33 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1092 2922 (by decide +kernel)) (Block.ok.part holds21_33 0 1047 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 1012 3002) (Block.part data21_32 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 1012 3002 (by decide +kernel)) (Block.ok.part holds21_32 0 1092 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_30 738 3276) (Block.part data21_31 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 738 3276 (by decide +kernel)) (Block.ok.part holds21_31 0 1012 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_29 682 3332) (Block.part data21_30 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 682 3332 (by decide +kernel)) (Block.ok.part holds21_30 0 738 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_28 696 3317) (Block.part data21_29 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 696 3317 (by decide +kernel)) (Block.ok.part holds21_29 0 682 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_27 772 3242) (Block.part data21_28 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 772 3242 (by decide +kernel)) (Block.ok.part holds21_28 0 696 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_26 916 3098) (Block.part data21_27 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 916 3098 (by decide +kernel)) (Block.ok.part holds21_27 0 772 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_25 1102 2912) (Block.part data21_26 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1102 2912 (by decide +kernel)) (Block.ok.part holds21_26 0 916 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_24 1346 2668) (Block.part data21_25 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1346 2668 (by decide +kernel)) (Block.ok.part holds21_25 0 1102 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_23 1625 2389) (Block.part data21_24 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1625 2389 (by decide +kernel)) (Block.ok.part holds21_24 0 1346 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_22 1753 2261) (Block.part data21_23 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1753 2261 (by decide +kernel)) (Block.ok.part holds21_23 0 1625 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 1843 2171) (Block.part data21_22 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1843 2171 (by decide +kernel)) (Block.ok.part holds21_22 0 1753 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 2114 1900) (Block.part data21_21 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2114 1900 (by decide +kernel)) (Block.ok.part holds21_21 0 1843 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 2552 1462) (Block.part data21_20 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2552 1462 (by decide +kernel)) (Block.ok.part holds21_20 0 2114 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 2881 1133) (Block.part data21_19 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2881 1133 (by decide +kernel)) (Block.ok.part holds21_19 0 2552 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 3256 758) (Block.part data21_18 0 2881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3256 758 (by decide +kernel)) (Block.ok.part holds21_18 0 2881 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 3554 460) (Block.part data21_17 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3554 460 (by decide +kernel)) (Block.ok.part holds21_17 0 3256 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 3930 84) (Block.part data21_16 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3930 84 (by decide +kernel)) (Block.ok.part holds21_16 0 3554 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_15 234 3696)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 234 3696 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 360 3654) (Block.part data21_15 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 360 3654 (by decide +kernel)) (Block.ok.part holds21_15 0 234 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 303 3711) (Block.part data21_14 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 303 3711 (by decide +kernel)) (Block.ok.part holds21_14 0 360 (by decide +kernel)))
