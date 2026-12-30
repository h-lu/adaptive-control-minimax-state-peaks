module

public import PeakReview.Proofs.Edge16S023.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,648 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_52 2561 1455) (Block.part data23_53 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 2561 1455 (by decide +kernel)) (Block.ok.part holds23_53 0 2405 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_51 2762 1254) (Block.part data23_52 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 2762 1254 (by decide +kernel)) (Block.ok.part holds23_52 0 2561 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_50 2926 1090) (Block.part data23_51 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 2926 1090 (by decide +kernel)) (Block.ok.part holds23_51 0 2762 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_49 2980 1036) (Block.part data23_50 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 2980 1036 (by decide +kernel)) (Block.ok.part holds23_50 0 2926 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_48 3139 877) (Block.part data23_49 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 3139 877 (by decide +kernel)) (Block.ok.part holds23_49 0 2980 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_47 3334 681) (Block.part data23_48 0 3139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 3334 681 (by decide +kernel)) (Block.ok.part holds23_48 0 3139 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_46 3699 317) (Block.part data23_47 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3699 317 (by decide +kernel)) (Block.ok.part holds23_47 0 3334 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_45 3923 93) (Block.part data23_46 0 3699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 3923 93 (by decide +kernel)) (Block.ok.part holds23_46 0 3699 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.part data23_45 11 3912)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_45 11 3912 (by decide +kernel))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_44 125 3891) (Block.part data23_45 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 125 3891 (by decide +kernel)) (Block.ok.part holds23_45 0 11 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_43 202 3814) (Block.part data23_44 0 125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 202 3814 (by decide +kernel)) (Block.ok.part holds23_44 0 125 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_42 199 3817) (Block.part data23_43 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 199 3817 (by decide +kernel)) (Block.ok.part holds23_43 0 202 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_41 169 3847) (Block.part data23_42 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 169 3847 (by decide +kernel)) (Block.ok.part holds23_42 0 199 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_40 179 3836) (Block.part data23_41 0 169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 179 3836 (by decide +kernel)) (Block.ok.part holds23_41 0 169 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_39 156 3860) (Block.part data23_40 0 179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 156 3860 (by decide +kernel)) (Block.ok.part holds23_40 0 179 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_38 34 3982) (Block.part data23_39 0 156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 34 3982 (by decide +kernel)) (Block.ok.part holds23_39 0 156 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add data23_37 (Block.part data23_38 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_37 (Block.ok.part holds23_38 0 34 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_35 3925 91) data23_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 3925 91 (by decide +kernel)) holds23_36)

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_34 3794 221) (Block.part data23_35 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3794 221 (by decide +kernel)) (Block.ok.part holds23_35 0 3925 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_33 3531 485) (Block.part data23_34 0 3794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3531 485 (by decide +kernel)) (Block.ok.part holds23_34 0 3794 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_32 3386 630) (Block.part data23_33 0 3531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 3386 630 (by decide +kernel)) (Block.ok.part holds23_33 0 3531 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_31 3223 793) (Block.part data23_32 0 3386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3223 793 (by decide +kernel)) (Block.ok.part holds23_32 0 3386 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_30 3065 951) (Block.part data23_31 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 3065 951 (by decide +kernel)) (Block.ok.part holds23_31 0 3223 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_29 2918 1098) (Block.part data23_30 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2918 1098 (by decide +kernel)) (Block.ok.part holds23_30 0 3065 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_28 2784 1232) (Block.part data23_29 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2784 1232 (by decide +kernel)) (Block.ok.part holds23_29 0 2918 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_27 2633 1382) (Block.part data23_28 0 2784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2633 1382 (by decide +kernel)) (Block.ok.part holds23_28 0 2784 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_26 2465 1551) (Block.part data23_27 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2465 1551 (by decide +kernel)) (Block.ok.part holds23_27 0 2633 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_25 2414 1602) (Block.part data23_26 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2414 1602 (by decide +kernel)) (Block.ok.part holds23_26 0 2465 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_24 2269 1747) (Block.part data23_25 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2269 1747 (by decide +kernel)) (Block.ok.part holds23_25 0 2414 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_23 2206 1810) (Block.part data23_24 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2206 1810 (by decide +kernel)) (Block.ok.part holds23_24 0 2269 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_22 2054 1962) (Block.part data23_23 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2054 1962 (by decide +kernel)) (Block.ok.part holds23_23 0 2206 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_21 1885 2131) (Block.part data23_22 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 1885 2131 (by decide +kernel)) (Block.ok.part holds23_22 0 2054 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_20 1728 2287) (Block.part data23_21 0 1885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1728 2287 (by decide +kernel)) (Block.ok.part holds23_21 0 1885 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_19 1502 2514) (Block.part data23_20 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1502 2514 (by decide +kernel)) (Block.ok.part holds23_20 0 1728 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_18 1336 2680) (Block.part data23_19 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1336 2680 (by decide +kernel)) (Block.ok.part holds23_19 0 1502 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_17 1143 2873) (Block.part data23_18 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1143 2873 (by decide +kernel)) (Block.ok.part holds23_18 0 1336 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_16 1052 2964) (Block.part data23_17 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1052 2964 (by decide +kernel)) (Block.ok.part holds23_17 0 1143 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_15 890 3126) (Block.part data23_16 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 890 3126 (by decide +kernel)) (Block.ok.part holds23_16 0 1052 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_14 918 3098) (Block.part data23_15 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 918 3098 (by decide +kernel)) (Block.ok.part holds23_15 0 890 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_13 796 3219) (Block.part data23_14 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 796 3219 (by decide +kernel)) (Block.ok.part holds23_14 0 918 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_12 769 3247) (Block.part data23_13 0 796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 769 3247 (by decide +kernel)) (Block.ok.part holds23_13 0 796 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_11 783 3233) (Block.part data23_12 0 769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 783 3233 (by decide +kernel)) (Block.ok.part holds23_12 0 769 (by decide +kernel)))
