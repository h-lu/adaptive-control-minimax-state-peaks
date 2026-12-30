module

public import PeakReview.Proofs.Edge16S081.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,468 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_45 3697 276) (Block.part data22_46 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 3697 276 (by decide +kernel)) (Block.ok.part holds22_46 0 3458 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_44 3712 262) (Block.part data22_45 0 3697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 3712 262 (by decide +kernel)) (Block.ok.part holds22_45 0 3697 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.part data22_44 50 3662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_44 50 3662 (by decide +kernel))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_43 549 3424) (Block.part data22_44 0 50))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 549 3424 (by decide +kernel)) (Block.ok.part holds22_44 0 50 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_42 898 3076) (Block.part data22_43 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 898 3076 (by decide +kernel)) (Block.ok.part holds22_43 0 549 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_41 1222 2752) (Block.part data22_42 0 898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 1222 2752 (by decide +kernel)) (Block.ok.part holds22_42 0 898 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_40 1680 2293) (Block.part data22_41 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1680 2293 (by decide +kernel)) (Block.ok.part holds22_41 0 1222 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_39 1933 2041) (Block.part data22_40 0 1680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 1933 2041 (by decide +kernel)) (Block.ok.part holds22_40 0 1680 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_38 2209 1764) (Block.part data22_39 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2209 1764 (by decide +kernel)) (Block.ok.part holds22_39 0 1933 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_37 2406 1568) (Block.part data22_38 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2406 1568 (by decide +kernel)) (Block.ok.part holds22_38 0 2209 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_36 2579 1394) (Block.part data22_37 0 2406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 2579 1394 (by decide +kernel)) (Block.ok.part holds22_37 0 2406 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_35 2837 1137) (Block.part data22_36 0 2579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 2837 1137 (by decide +kernel)) (Block.ok.part holds22_36 0 2579 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_34 3067 907) (Block.part data22_35 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3067 907 (by decide +kernel)) (Block.ok.part holds22_35 0 2837 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_33 3495 478) (Block.part data22_34 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3495 478 (by decide +kernel)) (Block.ok.part holds22_34 0 3067 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_32 3834 140) (Block.part data22_33 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3834 140 (by decide +kernel)) (Block.ok.part holds22_33 0 3495 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.part data22_32 173 3661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_32 173 3661 (by decide +kernel))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_31 370 3603) (Block.part data22_32 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 370 3603 (by decide +kernel)) (Block.ok.part holds22_32 0 173 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_30 446 3528) (Block.part data22_31 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 446 3528 (by decide +kernel)) (Block.ok.part holds22_31 0 370 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_29 464 3510) (Block.part data22_30 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 464 3510 (by decide +kernel)) (Block.ok.part holds22_30 0 446 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_28 473 3500) (Block.part data22_29 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 473 3500 (by decide +kernel)) (Block.ok.part holds22_29 0 464 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_27 383 3591) (Block.part data22_28 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 383 3591 (by decide +kernel)) (Block.ok.part holds22_28 0 473 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_26 197 3776) (Block.part data22_27 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 197 3776 (by decide +kernel)) (Block.ok.part holds22_27 0 383 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_24 3882 91) (Block.add data22_25 (Block.part data22_26 0 197)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3882 91 (by decide +kernel)) (Block.ok.add holds22_25 (Block.ok.part holds22_26 0 197 (by decide +kernel))))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_23 3525 449) (Block.part data22_24 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3525 449 (by decide +kernel)) (Block.ok.part holds22_24 0 3882 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_22 3209 765) (Block.part data22_23 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3209 765 (by decide +kernel)) (Block.ok.part holds22_23 0 3525 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_21 2991 982) (Block.part data22_22 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2991 982 (by decide +kernel)) (Block.ok.part holds22_22 0 3209 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_20 2766 1208) (Block.part data22_21 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2766 1208 (by decide +kernel)) (Block.ok.part holds22_21 0 2991 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_19 2555 1418) (Block.part data22_20 0 2766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2555 1418 (by decide +kernel)) (Block.ok.part holds22_20 0 2766 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_18 2328 1646) (Block.part data22_19 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2328 1646 (by decide +kernel)) (Block.ok.part holds22_19 0 2555 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_17 2272 1702) (Block.part data22_18 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2272 1702 (by decide +kernel)) (Block.ok.part holds22_18 0 2328 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_16 2287 1686) (Block.part data22_17 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2287 1686 (by decide +kernel)) (Block.ok.part holds22_17 0 2272 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_15 2259 1715) (Block.part data22_16 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2259 1715 (by decide +kernel)) (Block.ok.part holds22_16 0 2287 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_14 2341 1632) (Block.part data22_15 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2341 1632 (by decide +kernel)) (Block.ok.part holds22_15 0 2259 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 2406 1568) (Block.part data22_14 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2406 1568 (by decide +kernel)) (Block.ok.part holds22_14 0 2341 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 2446 1527) (Block.part data22_13 0 2406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2446 1527 (by decide +kernel)) (Block.ok.part holds22_13 0 2406 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 2603 1371) (Block.part data22_12 0 2446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2603 1371 (by decide +kernel)) (Block.ok.part holds22_12 0 2446 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 2707 1267) (Block.part data22_11 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2707 1267 (by decide +kernel)) (Block.ok.part holds22_11 0 2603 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 2745 1228) (Block.part data22_10 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2745 1228 (by decide +kernel)) (Block.ok.part holds22_10 0 2707 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 2831 1143) (Block.part data22_9 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2831 1143 (by decide +kernel)) (Block.ok.part holds22_9 0 2745 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 2825 1148) (Block.part data22_8 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2825 1148 (by decide +kernel)) (Block.ok.part holds22_8 0 2831 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 2715 1259) (Block.part data22_7 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2715 1259 (by decide +kernel)) (Block.ok.part holds22_7 0 2825 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2666 1308) (Block.part data22_6 0 2715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2666 1308 (by decide +kernel)) (Block.ok.part holds22_6 0 2715 (by decide +kernel)))
