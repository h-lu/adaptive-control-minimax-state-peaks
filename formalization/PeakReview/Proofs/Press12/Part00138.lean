module

public import PeakReview.Proofs.Press12.Part00132

/-! Terminal root 12. The kernel checks every transition on 146,724 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_58 : Block.ok 12 data35_58 :=
  Block.pass (b := (Block.add (Block.part data36_65 1259 2814) (Block.part data36_66 0 1552))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_65 1259 2814 (by decide +kernel)) (Block.ok.part holds36_66 0 1552 (by decide +kernel)))

theorem holds35_57 : Block.ok 12 data35_57 :=
  Block.pass (b := (Block.add (Block.part data36_64 817 3256) (Block.part data36_65 0 1259))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_64 817 3256 (by decide +kernel)) (Block.ok.part holds36_65 0 1259 (by decide +kernel)))

theorem holds35_56 : Block.ok 12 data35_56 :=
  Block.pass (b := (Block.add (Block.part data36_63 228 3845) (Block.part data36_64 0 817))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_63 228 3845 (by decide +kernel)) (Block.ok.part holds36_64 0 817 (by decide +kernel)))

theorem holds35_55 : Block.ok 12 data35_55 :=
  Block.pass (b := (Block.add (Block.part data36_61 3753 320) (Block.add data36_62 (Block.part data36_63 0 228)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_61 3753 320 (by decide +kernel)) (Block.ok.add holds36_62 (Block.ok.part holds36_63 0 228 (by decide +kernel))))

theorem holds35_54 : Block.ok 12 data35_54 :=
  Block.pass (b := (Block.add (Block.part data36_60 3194 879) (Block.part data36_61 0 3753))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_60 3194 879 (by decide +kernel)) (Block.ok.part holds36_61 0 3753 (by decide +kernel)))

theorem holds35_53 : Block.ok 12 data35_53 :=
  Block.pass (b := (Block.add (Block.part data36_59 2572 1501) (Block.part data36_60 0 3194))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_59 2572 1501 (by decide +kernel)) (Block.ok.part holds36_60 0 3194 (by decide +kernel)))

theorem holds35_52 : Block.ok 12 data35_52 :=
  Block.pass (b := (Block.add (Block.part data36_58 1965 2108) (Block.part data36_59 0 2572))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_58 1965 2108 (by decide +kernel)) (Block.ok.part holds36_59 0 2572 (by decide +kernel)))

theorem holds35_51 : Block.ok 12 data35_51 :=
  Block.pass (b := (Block.add (Block.part data36_57 1418 2655) (Block.part data36_58 0 1965))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_57 1418 2655 (by decide +kernel)) (Block.ok.part holds36_58 0 1965 (by decide +kernel)))

theorem holds35_50 : Block.ok 12 data35_50 :=
  Block.pass (b := (Block.add (Block.part data36_56 990 3083) (Block.part data36_57 0 1418))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_56 990 3083 (by decide +kernel)) (Block.ok.part holds36_57 0 1418 (by decide +kernel)))

theorem holds35_49 : Block.ok 12 data35_49 :=
  Block.pass (b := (Block.add (Block.part data36_55 365 3709) (Block.part data36_56 0 990))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_55 365 3709 (by decide +kernel)) (Block.ok.part holds36_56 0 990 (by decide +kernel)))

theorem holds35_48 : Block.ok 12 data35_48 :=
  Block.pass (b := (Block.add (Block.part data36_53 3975 98) (Block.add data36_54 (Block.part data36_55 0 365)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_53 3975 98 (by decide +kernel)) (Block.ok.add holds36_54 (Block.ok.part holds36_55 0 365 (by decide +kernel))))

theorem holds35_47 : Block.ok 12 data35_47 :=
  Block.pass (b := (Block.add (Block.part data36_52 3590 483) (Block.part data36_53 0 3975))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_52 3590 483 (by decide +kernel)) (Block.ok.part holds36_53 0 3975 (by decide +kernel)))

theorem holds35_46 : Block.ok 12 data35_46 :=
  Block.pass (b := (Block.add (Block.part data36_51 3059 1014) (Block.part data36_52 0 3590))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_51 3059 1014 (by decide +kernel)) (Block.ok.part holds36_52 0 3590 (by decide +kernel)))

theorem holds35_45 : Block.ok 12 data35_45 :=
  Block.pass (b := (Block.add (Block.part data36_50 2577 1496) (Block.part data36_51 0 3059))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_50 2577 1496 (by decide +kernel)) (Block.ok.part holds36_51 0 3059 (by decide +kernel)))

theorem holds35_44 : Block.ok 12 data35_44 :=
  Block.pass (b := (Block.add (Block.part data36_49 2084 1989) (Block.part data36_50 0 2577))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_49 2084 1989 (by decide +kernel)) (Block.ok.part holds36_50 0 2577 (by decide +kernel)))

theorem holds35_43 : Block.ok 12 data35_43 :=
  Block.pass (b := (Block.add (Block.part data36_48 1545 2528) (Block.part data36_49 0 2084))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_48 1545 2528 (by decide +kernel)) (Block.ok.part holds36_49 0 2084 (by decide +kernel)))

theorem holds35_42 : Block.ok 12 data35_42 :=
  Block.pass (b := (Block.add (Block.part data36_47 1124 2949) (Block.part data36_48 0 1545))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_47 1124 2949 (by decide +kernel)) (Block.ok.part holds36_48 0 1545 (by decide +kernel)))

theorem holds35_41 : Block.ok 12 data35_41 :=
  Block.pass (b := (Block.add (Block.part data36_46 710 3363) (Block.part data36_47 0 1124))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_46 710 3363 (by decide +kernel)) (Block.ok.part holds36_47 0 1124 (by decide +kernel)))

theorem holds35_40 : Block.ok 12 data35_40 :=
  Block.pass (b := (Block.add (Block.part data36_45 236 3837) (Block.part data36_46 0 710))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_45 236 3837 (by decide +kernel)) (Block.ok.part holds36_46 0 710 (by decide +kernel)))

theorem holds35_39 : Block.ok 12 data35_39 :=
  Block.pass (b := (Block.add (Block.part data36_43 3882 191) (Block.add data36_44 (Block.part data36_45 0 236)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_43 3882 191 (by decide +kernel)) (Block.ok.add holds36_44 (Block.ok.part holds36_45 0 236 (by decide +kernel))))

theorem holds35_38 : Block.ok 12 data35_38 :=
  Block.pass (b := (Block.add (Block.part data36_42 3467 606) (Block.part data36_43 0 3882))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_42 3467 606 (by decide +kernel)) (Block.ok.part holds36_43 0 3882 (by decide +kernel)))

theorem holds35_37 : Block.ok 12 data35_37 :=
  Block.pass (b := (Block.add (Block.part data36_41 3069 1005) (Block.part data36_42 0 3467))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_41 3069 1005 (by decide +kernel)) (Block.ok.part holds36_42 0 3467 (by decide +kernel)))

theorem holds35_36 : Block.ok 12 data35_36 :=
  Block.pass (b := (Block.add (Block.part data36_40 2631 1442) (Block.part data36_41 0 3069))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_40 2631 1442 (by decide +kernel)) (Block.ok.part holds36_41 0 3069 (by decide +kernel)))

theorem holds35_35 : Block.ok 12 data35_35 :=
  Block.pass (b := (Block.add (Block.part data36_39 2198 1875) (Block.part data36_40 0 2631))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_39 2198 1875 (by decide +kernel)) (Block.ok.part holds36_40 0 2631 (by decide +kernel)))

theorem holds35_34 : Block.ok 12 data35_34 :=
  Block.pass (b := (Block.add (Block.part data36_38 1752 2321) (Block.part data36_39 0 2198))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_38 1752 2321 (by decide +kernel)) (Block.ok.part holds36_39 0 2198 (by decide +kernel)))

theorem holds35_33 : Block.ok 12 data35_33 :=
  Block.pass (b := (Block.add (Block.part data36_37 1209 2864) (Block.part data36_38 0 1752))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_37 1209 2864 (by decide +kernel)) (Block.ok.part holds36_38 0 1752 (by decide +kernel)))

theorem holds35_32 : Block.ok 12 data35_32 :=
  Block.pass (b := (Block.add (Block.part data36_36 680 3393) (Block.part data36_37 0 1209))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_36 680 3393 (by decide +kernel)) (Block.ok.part holds36_37 0 1209 (by decide +kernel)))

theorem holds35_31 : Block.ok 12 data35_31 :=
  Block.pass (b := (Block.add (Block.part data36_35 296 3777) (Block.part data36_36 0 680))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_35 296 3777 (by decide +kernel)) (Block.ok.part holds36_36 0 680 (by decide +kernel)))

theorem holds35_30 : Block.ok 12 data35_30 :=
  Block.pass (b := (Block.add (Block.part data36_33 3997 76) (Block.add data36_34 (Block.part data36_35 0 296)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_33 3997 76 (by decide +kernel)) (Block.ok.add holds36_34 (Block.ok.part holds36_35 0 296 (by decide +kernel))))

theorem holds35_29 : Block.ok 12 data35_29 :=
  Block.pass (b := (Block.add (Block.part data36_32 3544 529) (Block.part data36_33 0 3997))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_32 3544 529 (by decide +kernel)) (Block.ok.part holds36_33 0 3997 (by decide +kernel)))

theorem holds35_28 : Block.ok 12 data35_28 :=
  Block.pass (b := (Block.add (Block.part data36_31 3212 861) (Block.part data36_32 0 3544))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_31 3212 861 (by decide +kernel)) (Block.ok.part holds36_32 0 3544 (by decide +kernel)))

theorem holds35_27 : Block.ok 12 data35_27 :=
  Block.pass (b := (Block.add (Block.part data36_30 2761 1312) (Block.part data36_31 0 3212))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_30 2761 1312 (by decide +kernel)) (Block.ok.part holds36_31 0 3212 (by decide +kernel)))

theorem holds35_26 : Block.ok 12 data35_26 :=
  Block.pass (b := (Block.add (Block.part data36_29 2364 1709) (Block.part data36_30 0 2761))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_29 2364 1709 (by decide +kernel)) (Block.ok.part holds36_30 0 2761 (by decide +kernel)))

theorem holds35_25 : Block.ok 12 data35_25 :=
  Block.pass (b := (Block.add (Block.part data36_28 1904 2169) (Block.part data36_29 0 2364))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_28 1904 2169 (by decide +kernel)) (Block.ok.part holds36_29 0 2364 (by decide +kernel)))

theorem holds35_24 : Block.ok 12 data35_24 :=
  Block.pass (b := (Block.add (Block.part data36_27 1462 2612) (Block.part data36_28 0 1904))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_27 1462 2612 (by decide +kernel)) (Block.ok.part holds36_28 0 1904 (by decide +kernel)))

theorem holds35_23 : Block.ok 12 data35_23 :=
  Block.pass (b := (Block.add (Block.part data36_26 888 3185) (Block.part data36_27 0 1462))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_26 888 3185 (by decide +kernel)) (Block.ok.part holds36_27 0 1462 (by decide +kernel)))
