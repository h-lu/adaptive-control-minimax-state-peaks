module

public import PeakReview.Proofs.Edge16S026.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,993 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1822 2195) (Block.part data23_4 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1822 2195 (by decide +kernel)) (Block.ok.part holds23_4 0 1239 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2362 1655) (Block.part data23_3 0 1822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2362 1655 (by decide +kernel)) (Block.ok.part holds23_3 0 1822 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2829 1188) (Block.part data23_2 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2829 1188 (by decide +kernel)) (Block.ok.part holds23_2 0 2362 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3372 644) (Block.part data23_1 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3372 644 (by decide +kernel)) (Block.ok.part holds23_1 0 2829 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3372)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3372 (by decide +kernel))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.part data22_58 658 3324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_58 658 3324 (by decide +kernel))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part data22_57 1115 2866) (Block.part data22_58 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_57 1115 2866 (by decide +kernel)) (Block.ok.part holds22_58 0 658 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part data22_56 1555 2426) (Block.part data22_57 0 1115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_56 1555 2426 (by decide +kernel)) (Block.ok.part holds22_57 0 1115 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_55 2056 1925) (Block.part data22_56 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 2056 1925 (by decide +kernel)) (Block.ok.part holds22_56 0 1555 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_54 2442 1540) (Block.part data22_55 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 2442 1540 (by decide +kernel)) (Block.ok.part holds22_55 0 2056 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_53 2681 1300) (Block.part data22_54 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 2681 1300 (by decide +kernel)) (Block.ok.part holds22_54 0 2442 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_52 2894 1087) (Block.part data22_53 0 2681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 2894 1087 (by decide +kernel)) (Block.ok.part holds22_53 0 2681 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_51 3314 667) (Block.part data22_52 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 3314 667 (by decide +kernel)) (Block.ok.part holds22_52 0 2894 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_50 3748 233) (Block.part data22_51 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 3748 233 (by decide +kernel)) (Block.ok.part holds22_51 0 3314 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_49 3968 14) (Block.part data22_50 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 3968 14 (by decide +kernel)) (Block.ok.part holds22_50 0 3748 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.part data22_49 316 3652)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_49 316 3652 (by decide +kernel))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_48 763 3218) (Block.part data22_49 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 763 3218 (by decide +kernel)) (Block.ok.part holds22_49 0 316 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_47 1040 2941) (Block.part data22_48 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 1040 2941 (by decide +kernel)) (Block.ok.part holds22_48 0 763 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_46 1342 2639) (Block.part data22_47 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 1342 2639 (by decide +kernel)) (Block.ok.part holds22_47 0 1040 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_45 1483 2498) (Block.part data22_46 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 1483 2498 (by decide +kernel)) (Block.ok.part holds22_46 0 1342 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_44 1789 2193) (Block.part data22_45 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1789 2193 (by decide +kernel)) (Block.ok.part holds22_45 0 1483 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_43 2045 1936) (Block.part data22_44 0 1789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 2045 1936 (by decide +kernel)) (Block.ok.part holds22_44 0 1789 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_42 2319 1662) (Block.part data22_43 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 2319 1662 (by decide +kernel)) (Block.ok.part holds22_43 0 2045 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_41 2552 1429) (Block.part data22_42 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 2552 1429 (by decide +kernel)) (Block.ok.part holds22_42 0 2319 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_40 2767 1214) (Block.part data22_41 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2767 1214 (by decide +kernel)) (Block.ok.part holds22_41 0 2552 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_39 3012 970) (Block.part data22_40 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 3012 970 (by decide +kernel)) (Block.ok.part holds22_40 0 2767 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_38 3295 686) (Block.part data22_39 0 3012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 3295 686 (by decide +kernel)) (Block.ok.part holds22_39 0 3012 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_37 3698 283) (Block.part data22_38 0 3295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3698 283 (by decide +kernel)) (Block.ok.part holds22_38 0 3295 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.part data22_37 76 3622)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_37 76 3622 (by decide +kernel))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 534 3447) (Block.part data22_37 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 534 3447 (by decide +kernel)) (Block.ok.part holds22_37 0 76 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_35 719 3262) (Block.part data22_36 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 719 3262 (by decide +kernel)) (Block.ok.part holds22_36 0 534 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 788 3194) (Block.part data22_35 0 719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 788 3194 (by decide +kernel)) (Block.ok.part holds22_35 0 719 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 946 3035) (Block.part data22_34 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 946 3035 (by decide +kernel)) (Block.ok.part holds22_34 0 788 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 1141 2840) (Block.part data22_33 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 1141 2840 (by decide +kernel)) (Block.ok.part holds22_33 0 946 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 1267 2714) (Block.part data22_32 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 1267 2714 (by decide +kernel)) (Block.ok.part holds22_32 0 1141 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 1229 2752) (Block.part data22_31 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1229 2752 (by decide +kernel)) (Block.ok.part holds22_31 0 1267 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 1300 2682) (Block.part data22_30 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1300 2682 (by decide +kernel)) (Block.ok.part holds22_30 0 1229 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 1440 2541) (Block.part data22_29 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 1440 2541 (by decide +kernel)) (Block.ok.part holds22_29 0 1300 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 1444 2537) (Block.part data22_28 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1444 2537 (by decide +kernel)) (Block.ok.part holds22_28 0 1440 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 1448 2533) (Block.part data22_27 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1448 2533 (by decide +kernel)) (Block.ok.part holds22_27 0 1444 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 1395 2586) (Block.part data22_26 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1395 2586 (by decide +kernel)) (Block.ok.part holds22_26 0 1448 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 1332 2650) (Block.part data22_25 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1332 2650 (by decide +kernel)) (Block.ok.part holds22_25 0 1395 (by decide +kernel)))
