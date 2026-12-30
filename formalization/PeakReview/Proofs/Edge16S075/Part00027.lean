module

public import PeakReview.Proofs.Edge16S075.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,880 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_53 3343 635) (Block.part data22_54 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 3343 635 (by decide +kernel)) (Block.ok.part holds22_54 0 3099 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_52 3529 448) (Block.part data22_53 0 3343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 3529 448 (by decide +kernel)) (Block.ok.part holds22_53 0 3343 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_51 3499 478) (Block.part data22_52 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 3499 478 (by decide +kernel)) (Block.ok.part holds22_52 0 3529 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_50 3491 487) (Block.part data22_51 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 3491 487 (by decide +kernel)) (Block.ok.part holds22_51 0 3499 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_49 3511 466) (Block.part data22_50 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 3511 466 (by decide +kernel)) (Block.ok.part holds22_50 0 3491 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_48 3630 348) (Block.part data22_49 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 3630 348 (by decide +kernel)) (Block.ok.part holds22_49 0 3511 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_47 3600 377) (Block.part data22_48 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3600 377 (by decide +kernel)) (Block.ok.part holds22_48 0 3630 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_46 3428 550) (Block.part data22_47 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 3428 550 (by decide +kernel)) (Block.ok.part holds22_47 0 3600 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_45 3428 549) (Block.part data22_46 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 3428 549 (by decide +kernel)) (Block.ok.part holds22_46 0 3428 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_44 3557 421) (Block.part data22_45 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 3557 421 (by decide +kernel)) (Block.ok.part holds22_45 0 3428 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_43 3768 209) (Block.part data22_44 0 3557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 3768 209 (by decide +kernel)) (Block.ok.part holds22_44 0 3557 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.part data22_43 156 3612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_43 156 3612 (by decide +kernel))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_42 440 3538) (Block.part data22_43 0 156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 440 3538 (by decide +kernel)) (Block.ok.part holds22_43 0 156 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_41 671 3306) (Block.part data22_42 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 671 3306 (by decide +kernel)) (Block.ok.part holds22_42 0 440 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_40 626 3351) (Block.part data22_41 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 626 3351 (by decide +kernel)) (Block.ok.part holds22_41 0 671 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_39 484 3494) (Block.part data22_40 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 484 3494 (by decide +kernel)) (Block.ok.part holds22_40 0 626 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 413 3564) (Block.part data22_39 0 484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 413 3564 (by decide +kernel)) (Block.ok.part holds22_39 0 484 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 515 3463) (Block.part data22_38 0 413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 515 3463 (by decide +kernel)) (Block.ok.part holds22_38 0 413 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 638 3339) (Block.part data22_37 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 638 3339 (by decide +kernel)) (Block.ok.part holds22_37 0 515 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 848 3130) (Block.part data22_36 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 848 3130 (by decide +kernel)) (Block.ok.part holds22_36 0 638 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 980 2997) (Block.part data22_35 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 980 2997 (by decide +kernel)) (Block.ok.part holds22_35 0 848 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 1164 2814) (Block.part data22_34 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1164 2814 (by decide +kernel)) (Block.ok.part holds22_34 0 980 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 1444 2533) (Block.part data22_33 0 1164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 1444 2533 (by decide +kernel)) (Block.ok.part holds22_33 0 1164 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 1743 2234) (Block.part data22_32 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1743 2234 (by decide +kernel)) (Block.ok.part holds22_32 0 1444 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 2110 1868) (Block.part data22_31 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2110 1868 (by decide +kernel)) (Block.ok.part holds22_31 0 1743 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 2324 1653) (Block.part data22_30 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2324 1653 (by decide +kernel)) (Block.ok.part holds22_30 0 2110 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 2738 1240) (Block.part data22_29 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2738 1240 (by decide +kernel)) (Block.ok.part holds22_29 0 2324 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 3201 776) (Block.part data22_28 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 3201 776 (by decide +kernel)) (Block.ok.part holds22_28 0 2738 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 3495 483) (Block.part data22_27 0 3201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3495 483 (by decide +kernel)) (Block.ok.part holds22_27 0 3201 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 3891 86) (Block.part data22_26 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3891 86 (by decide +kernel)) (Block.ok.part holds22_26 0 3495 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.part data22_25 380 3511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_25 380 3511 (by decide +kernel))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 918 3060) (Block.part data22_25 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 918 3060 (by decide +kernel)) (Block.ok.part holds22_25 0 380 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 1641 2336) (Block.part data22_24 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 1641 2336 (by decide +kernel)) (Block.ok.part holds22_24 0 918 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 2283 1695) (Block.part data22_23 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2283 1695 (by decide +kernel)) (Block.ok.part holds22_23 0 1641 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_21 2803 1174) (Block.part data22_22 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2803 1174 (by decide +kernel)) (Block.ok.part holds22_22 0 2283 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_20 3184 793) (Block.part data22_21 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3184 793 (by decide +kernel)) (Block.ok.part holds22_21 0 2803 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 3569 409) (Block.part data22_20 0 3184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3569 409 (by decide +kernel)) (Block.ok.part holds22_20 0 3184 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_19 48 3521)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_19 48 3521 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 464 3513) (Block.part data22_19 0 48))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 464 3513 (by decide +kernel)) (Block.ok.part holds22_19 0 48 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 904 3074) (Block.part data22_18 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 904 3074 (by decide +kernel)) (Block.ok.part holds22_18 0 464 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 1372 2605) (Block.part data22_17 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1372 2605 (by decide +kernel)) (Block.ok.part holds22_17 0 904 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 1751 2227) (Block.part data22_16 0 1372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1751 2227 (by decide +kernel)) (Block.ok.part holds22_16 0 1372 (by decide +kernel)))
