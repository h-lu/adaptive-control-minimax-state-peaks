module

public import PeakReview.Proofs.Edge16S078.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,311 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_77 3725 261) (Block.add data18_78 (Block.part data18_79 0 1032)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 3725 261 (by decide +kernel)) (Block.ok.add holds18_78 (Block.ok.part holds18_79 0 1032 (by decide +kernel))))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_76 2407 1579) (Block.part data18_77 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_76 2407 1579 (by decide +kernel)) (Block.ok.part holds18_77 0 3725 (by decide +kernel)))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_75 1102 2885) (Block.part data18_76 0 2407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 1102 2885 (by decide +kernel)) (Block.ok.part holds18_76 0 2407 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_73 3846 141) (Block.add data18_74 (Block.part data18_75 0 1102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_73 3846 141 (by decide +kernel)) (Block.ok.add holds18_74 (Block.ok.part holds18_75 0 1102 (by decide +kernel))))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_72 2529 1457) (Block.part data18_73 0 3846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 2529 1457 (by decide +kernel)) (Block.ok.part holds18_73 0 3846 (by decide +kernel)))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_71 1252 2734) (Block.part data18_72 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_71 1252 2734 (by decide +kernel)) (Block.ok.part holds18_72 0 2529 (by decide +kernel)))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_70 39 3948) (Block.part data18_71 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 39 3948 (by decide +kernel)) (Block.ok.part holds18_71 0 1252 (by decide +kernel)))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_68 3041 946) (Block.add data18_69 (Block.part data18_70 0 39)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 3041 946 (by decide +kernel)) (Block.ok.add holds18_69 (Block.ok.part holds18_70 0 39 (by decide +kernel))))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_67 2011 1975) (Block.part data18_68 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 2011 1975 (by decide +kernel)) (Block.ok.part holds18_68 0 3041 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_66 1003 2983) (Block.part data18_67 0 2011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 1003 2983 (by decide +kernel)) (Block.ok.part holds18_67 0 2011 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_64 3923 63) (Block.add data18_65 (Block.part data18_66 0 1003)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 3923 63 (by decide +kernel)) (Block.ok.add holds18_65 (Block.ok.part holds18_66 0 1003 (by decide +kernel))))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_63 2914 1073) (Block.part data18_64 0 3923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 2914 1073 (by decide +kernel)) (Block.ok.part holds18_64 0 3923 (by decide +kernel)))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_62 1785 2201) (Block.part data18_63 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 1785 2201 (by decide +kernel)) (Block.ok.part holds18_63 0 2914 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_61 771 3215) (Block.part data18_62 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 771 3215 (by decide +kernel)) (Block.ok.part holds18_62 0 1785 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_59 3554 432) (Block.add data18_60 (Block.part data18_61 0 771)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 3554 432 (by decide +kernel)) (Block.ok.add holds18_60 (Block.ok.part holds18_61 0 771 (by decide +kernel))))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_58 2472 1515) (Block.part data18_59 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 2472 1515 (by decide +kernel)) (Block.ok.part holds18_59 0 3554 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_57 1401 2585) (Block.part data18_58 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1401 2585 (by decide +kernel)) (Block.ok.part holds18_58 0 2472 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_56 218 3768) (Block.part data18_57 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 218 3768 (by decide +kernel)) (Block.ok.part holds18_57 0 1401 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_54 3001 985) (Block.add data18_55 (Block.part data18_56 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 3001 985 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 218 (by decide +kernel))))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_53 1801 2186) (Block.part data18_54 0 3001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1801 2186 (by decide +kernel)) (Block.ok.part holds18_54 0 3001 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_52 513 3473) (Block.part data18_53 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 513 3473 (by decide +kernel)) (Block.ok.part holds18_53 0 1801 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_50 3358 629) (Block.add data18_51 (Block.part data18_52 0 513)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 3358 629 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 513 (by decide +kernel))))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_49 2274 1712) (Block.part data18_50 0 3358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2274 1712 (by decide +kernel)) (Block.ok.part holds18_50 0 3358 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_48 1312 2675) (Block.part data18_49 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1312 2675 (by decide +kernel)) (Block.ok.part holds18_49 0 2274 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_47 316 3670) (Block.part data18_48 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 316 3670 (by decide +kernel)) (Block.ok.part holds18_48 0 1312 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_45 3364 623) (Block.add data18_46 (Block.part data18_47 0 316)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 3364 623 (by decide +kernel)) (Block.ok.add holds18_46 (Block.ok.part holds18_47 0 316 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 2327 1659) (Block.part data18_45 0 3364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 2327 1659 (by decide +kernel)) (Block.ok.part holds18_45 0 3364 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_43 1332 2654) (Block.part data18_44 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 1332 2654 (by decide +kernel)) (Block.ok.part holds18_44 0 2327 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 463 3524) (Block.part data18_43 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 463 3524 (by decide +kernel)) (Block.ok.part holds18_43 0 1332 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 3458 529) (Block.add data18_41 (Block.part data18_42 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3458 529 (by decide +kernel)) (Block.ok.add holds18_41 (Block.ok.part holds18_42 0 463 (by decide +kernel))))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 2517 1469) (Block.part data18_40 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 2517 1469 (by decide +kernel)) (Block.ok.part holds18_40 0 3458 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 1604 2382) (Block.part data18_39 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 1604 2382 (by decide +kernel)) (Block.ok.part holds18_39 0 2517 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 825 3162) (Block.part data18_38 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 825 3162 (by decide +kernel)) (Block.ok.part holds18_38 0 1604 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 45 3941) (Block.part data18_37 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 45 3941 (by decide +kernel)) (Block.ok.part holds18_37 0 825 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 3064 922) (Block.add data18_35 (Block.part data18_36 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3064 922 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 45 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 2218 1768) (Block.part data18_34 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2218 1768 (by decide +kernel)) (Block.ok.part holds18_34 0 3064 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 1156 2831) (Block.part data18_33 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1156 2831 (by decide +kernel)) (Block.ok.part holds18_33 0 2218 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_31 47 3939) (Block.part data18_32 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 47 3939 (by decide +kernel)) (Block.ok.part holds18_32 0 1156 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 2926 1060) (Block.add data18_30 (Block.part data18_31 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2926 1060 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 47 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 1830 2156) (Block.part data18_29 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1830 2156 (by decide +kernel)) (Block.ok.part holds18_29 0 2926 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_27 827 3160) (Block.part data18_28 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 827 3160 (by decide +kernel)) (Block.ok.part holds18_28 0 1830 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 3644 343) (Block.add data18_26 (Block.part data18_27 0 827)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3644 343 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 827 (by decide +kernel))))
