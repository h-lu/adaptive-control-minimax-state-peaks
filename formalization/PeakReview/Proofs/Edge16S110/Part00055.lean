module

public import PeakReview.Proofs.Edge16S110.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,626 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_81 1180 2820) (Block.part data18_82 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_81 1180 2820 (by decide +kernel)) (Block.ok.part holds18_82 0 2661 (by decide +kernel)))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_79 3647 352) (Block.add data18_80 (Block.part data18_81 0 1180)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 3647 352 (by decide +kernel)) (Block.ok.add holds18_80 (Block.ok.part holds18_81 0 1180 (by decide +kernel))))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_78 1871 2129) (Block.part data18_79 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 1871 2129 (by decide +kernel)) (Block.ok.part holds18_79 0 3647 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_77 227 3772) (Block.part data18_78 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 227 3772 (by decide +kernel)) (Block.ok.part holds18_78 0 1871 (by decide +kernel)))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_75 2593 1407) (Block.add data18_76 (Block.part data18_77 0 227)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 2593 1407 (by decide +kernel)) (Block.ok.add holds18_76 (Block.ok.part holds18_77 0 227 (by decide +kernel))))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_74 1300 2699) (Block.part data18_75 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 1300 2699 (by decide +kernel)) (Block.ok.part holds18_75 0 2593 (by decide +kernel)))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_72 3554 446) (Block.add data18_73 (Block.part data18_74 0 1300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 3554 446 (by decide +kernel)) (Block.ok.add holds18_73 (Block.ok.part holds18_74 0 1300 (by decide +kernel))))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_71 1962 2037) (Block.part data18_72 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_71 1962 2037 (by decide +kernel)) (Block.ok.part holds18_72 0 3554 (by decide +kernel)))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_70 516 3483) (Block.part data18_71 0 1962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 516 3483 (by decide +kernel)) (Block.ok.part holds18_71 0 1962 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_68 2899 1100) (Block.add data18_69 (Block.part data18_70 0 516)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 2899 1100 (by decide +kernel)) (Block.ok.add holds18_69 (Block.ok.part holds18_70 0 516 (by decide +kernel))))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_67 1173 2826) (Block.part data18_68 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 1173 2826 (by decide +kernel)) (Block.ok.part holds18_68 0 2899 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_65 3508 491) (Block.add data18_66 (Block.part data18_67 0 1173)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 3508 491 (by decide +kernel)) (Block.ok.add holds18_66 (Block.ok.part holds18_67 0 1173 (by decide +kernel))))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_64 1875 2124) (Block.part data18_65 0 3508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 1875 2124 (by decide +kernel)) (Block.ok.part holds18_65 0 3508 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_63 153 3847) (Block.part data18_64 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 153 3847 (by decide +kernel)) (Block.ok.part holds18_64 0 1875 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_61 2791 1208) (Block.add data18_62 (Block.part data18_63 0 153)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 2791 1208 (by decide +kernel)) (Block.ok.add holds18_62 (Block.ok.part holds18_63 0 153 (by decide +kernel))))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_60 1277 2723) (Block.part data18_61 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 1277 2723 (by decide +kernel)) (Block.ok.part holds18_61 0 2791 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_58 3732 267) (Block.add data18_59 (Block.part data18_60 0 1277)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 3732 267 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 1277 (by decide +kernel))))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_57 2016 1984) (Block.part data18_58 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 2016 1984 (by decide +kernel)) (Block.ok.part holds18_58 0 3732 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_56 609 3390) (Block.part data18_57 0 2016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 609 3390 (by decide +kernel)) (Block.ok.part holds18_57 0 2016 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_54 3379 620) (Block.add data18_55 (Block.part data18_56 0 609)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 3379 620 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 609 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_53 1990 2009) (Block.part data18_54 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1990 2009 (by decide +kernel)) (Block.ok.part holds18_54 0 3379 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_52 705 3295) (Block.part data18_53 0 1990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 705 3295 (by decide +kernel)) (Block.ok.part holds18_53 0 1990 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_50 3366 633) (Block.add data18_51 (Block.part data18_52 0 705)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3366 633 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 705 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_49 1869 2131) (Block.part data18_50 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1869 2131 (by decide +kernel)) (Block.ok.part holds18_50 0 3366 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_48 459 3540) (Block.part data18_49 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 459 3540 (by decide +kernel)) (Block.ok.part holds18_49 0 1869 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_46 3023 977) (Block.add data18_47 (Block.part data18_48 0 459)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3023 977 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 459 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 1820 2179) (Block.part data18_46 0 3023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1820 2179 (by decide +kernel)) (Block.ok.part holds18_46 0 3023 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_44 340 3659) (Block.part data18_45 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 340 3659 (by decide +kernel)) (Block.ok.part holds18_45 0 1820 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 3037 962) (Block.add data18_43 (Block.part data18_44 0 340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3037 962 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 340 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 1639 2360) (Block.part data18_42 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1639 2360 (by decide +kernel)) (Block.ok.part holds18_42 0 3037 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_40 75 3925) (Block.part data18_41 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 75 3925 (by decide +kernel)) (Block.ok.part holds18_41 0 1639 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 2631 1368) (Block.add data18_39 (Block.part data18_40 0 75)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2631 1368 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 75 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 1314 2686) (Block.part data18_38 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1314 2686 (by decide +kernel)) (Block.ok.part holds18_38 0 2631 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 3800 199) (Block.add data18_36 (Block.part data18_37 0 1314)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3800 199 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 1314 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 2354 1646) (Block.part data18_35 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2354 1646 (by decide +kernel)) (Block.ok.part holds18_35 0 3800 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 1024 2975) (Block.part data18_34 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1024 2975 (by decide +kernel)) (Block.ok.part holds18_34 0 2354 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 3627 373) (Block.add data18_32 (Block.part data18_33 0 1024)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3627 373 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 1024 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 2322 1677) (Block.part data18_31 0 3627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2322 1677 (by decide +kernel)) (Block.ok.part holds18_31 0 3627 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 1173 2826) (Block.part data18_30 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1173 2826 (by decide +kernel)) (Block.ok.part holds18_30 0 2322 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 3986 13) (Block.add data18_28 (Block.part data18_29 0 1173)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3986 13 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 1173 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 2692 1308) (Block.part data18_27 0 3986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2692 1308 (by decide +kernel)) (Block.ok.part holds18_27 0 3986 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 1611 2388) (Block.part data18_26 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1611 2388 (by decide +kernel)) (Block.ok.part holds18_26 0 2692 (by decide +kernel)))
