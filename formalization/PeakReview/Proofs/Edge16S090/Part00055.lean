module

public import PeakReview.Proofs.Edge16S090.Part00048

/-! Terminal root 16. The kernel checks every transition on 166,976 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 327 3661) (Block.part data22_3 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 327 3661 (by decide +kernel)) (Block.ok.part holds22_3 0 342 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 145 3843) (Block.part data22_2 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 145 3843 (by decide +kernel)) (Block.ok.part holds22_2 0 327 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 145 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.part data21_57 1066 2906)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_57 1066 2906 (by decide +kernel))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_56 1986 1986) (Block.part data21_57 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 1986 1986 (by decide +kernel)) (Block.ok.part holds21_57 0 1066 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_55 2714 1258) (Block.part data21_56 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 2714 1258 (by decide +kernel)) (Block.ok.part holds21_56 0 1986 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_54 3374 597) (Block.part data21_55 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 3374 597 (by decide +kernel)) (Block.ok.part holds21_55 0 2714 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_53 3962 10) (Block.part data21_54 0 3374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 3962 10 (by decide +kernel)) (Block.ok.part holds21_54 0 3374 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.part data21_53 690 3272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_53 690 3272 (by decide +kernel))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_52 1407 2565) (Block.part data21_53 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1407 2565 (by decide +kernel)) (Block.ok.part holds21_53 0 690 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_51 1931 2040) (Block.part data21_52 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1931 2040 (by decide +kernel)) (Block.ok.part holds21_52 0 1407 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_50 2272 1700) (Block.part data21_51 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2272 1700 (by decide +kernel)) (Block.ok.part holds21_51 0 1931 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_49 2738 1234) (Block.part data21_50 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2738 1234 (by decide +kernel)) (Block.ok.part holds21_50 0 2272 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_48 3099 872) (Block.part data21_49 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3099 872 (by decide +kernel)) (Block.ok.part holds21_49 0 2738 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_47 3507 465) (Block.part data21_48 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3507 465 (by decide +kernel)) (Block.ok.part holds21_48 0 3099 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_46 3867 105) (Block.part data21_47 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3867 105 (by decide +kernel)) (Block.ok.part holds21_47 0 3507 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.part data21_46 269 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_46 269 3598 (by decide +kernel))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_45 789 3182) (Block.part data21_46 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 789 3182 (by decide +kernel)) (Block.ok.part holds21_46 0 269 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_44 1334 2638) (Block.part data21_45 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1334 2638 (by decide +kernel)) (Block.ok.part holds21_45 0 789 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_43 1743 2229) (Block.part data21_44 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1743 2229 (by decide +kernel)) (Block.ok.part holds21_44 0 1334 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_42 2235 1737) (Block.part data21_43 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2235 1737 (by decide +kernel)) (Block.ok.part holds21_43 0 1743 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_41 2579 1392) (Block.part data21_42 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2579 1392 (by decide +kernel)) (Block.ok.part holds21_42 0 2235 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_40 2882 1090) (Block.part data21_41 0 2579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2882 1090 (by decide +kernel)) (Block.ok.part holds21_41 0 2579 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_39 3032 940) (Block.part data21_40 0 2882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3032 940 (by decide +kernel)) (Block.ok.part holds21_40 0 2882 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_38 3070 901) (Block.part data21_39 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3070 901 (by decide +kernel)) (Block.ok.part holds21_39 0 3032 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_37 3138 834) (Block.part data21_38 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3138 834 (by decide +kernel)) (Block.ok.part holds21_38 0 3070 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_36 3431 541) (Block.part data21_37 0 3138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3431 541 (by decide +kernel)) (Block.ok.part holds21_37 0 3138 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_35 3614 357) (Block.part data21_36 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3614 357 (by decide +kernel)) (Block.ok.part holds21_36 0 3431 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_34 3710 262) (Block.part data21_35 0 3614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3710 262 (by decide +kernel)) (Block.ok.part holds21_35 0 3614 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_33 3733 239) (Block.part data21_34 0 3710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3733 239 (by decide +kernel)) (Block.ok.part holds21_34 0 3710 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_32 3810 161) (Block.part data21_33 0 3733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3810 161 (by decide +kernel)) (Block.ok.part holds21_33 0 3733 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_31 3794 178) (Block.part data21_32 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3794 178 (by decide +kernel)) (Block.ok.part holds21_32 0 3810 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_30 3753 219) (Block.part data21_31 0 3794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3753 219 (by decide +kernel)) (Block.ok.part holds21_31 0 3794 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_29 3604 367) (Block.part data21_30 0 3753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3604 367 (by decide +kernel)) (Block.ok.part holds21_30 0 3753 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_28 3458 514) (Block.part data21_29 0 3604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3458 514 (by decide +kernel)) (Block.ok.part holds21_29 0 3604 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_27 3308 664) (Block.part data21_28 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3308 664 (by decide +kernel)) (Block.ok.part holds21_28 0 3458 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_26 3048 924) (Block.part data21_27 0 3308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3048 924 (by decide +kernel)) (Block.ok.part holds21_27 0 3308 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_25 2941 1030) (Block.part data21_26 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 2941 1030 (by decide +kernel)) (Block.ok.part holds21_26 0 3048 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_24 2690 1282) (Block.part data21_25 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2690 1282 (by decide +kernel)) (Block.ok.part holds21_25 0 2941 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_23 2639 1333) (Block.part data21_24 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2639 1333 (by decide +kernel)) (Block.ok.part holds21_24 0 2690 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_22 2544 1427) (Block.part data21_23 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2544 1427 (by decide +kernel)) (Block.ok.part holds21_23 0 2639 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_21 2342 1630) (Block.part data21_22 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2342 1630 (by decide +kernel)) (Block.ok.part holds21_22 0 2544 (by decide +kernel)))
